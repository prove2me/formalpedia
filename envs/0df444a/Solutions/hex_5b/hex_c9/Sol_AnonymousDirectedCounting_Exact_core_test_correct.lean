-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.core_test_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:55:39.294641+00:00
-- url     : https://prove2.me/submissions/fa7b4fe7-d1af-479c-81d1-6745edc223c3

import Mathlib
import Definitions.hex_a7.hex_c4.Def_AnonymousDirectedCounting_Exact_Protocols
import Definitions.hex_b3.hex_23.Def_AnonymousDirectedCounting_Exact_LocalCost
import Definitions.hex_73.hex_24.Def_AnonymousDirectedCounting_Exact_CandidateTest
import Theorems.hex_7e.hex_9c.Thm_AnonymousDirectedCounting_Exact_credit_conservation
import Theorems.hex_68.hex_45.Thm_AnonymousDirectedCounting_Exact_flat_level_recovery
import Theorems.hex_c9.hex_a2.Thm_AnonymousDirectedCounting_Exact_causal_support_growth
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace ADCBasic
open scoped Classical
theorem vistaLevel_succ_of_ne (t : ℕ) (v : History (t + 1)) (r : ℕ) (hr : r ≠ t + 1) :
    vistaLevel (t + 1) v r = vistaLevel t (parent v) r ∪
      (redTails v).toFinset.biUnion (fun u => vistaLevel t u r) := by
  rw [vistaLevel, dif_neg hr]
theorem vistaLevel_zero_zero (v : History 0) : vistaLevel 0 v 0 = {v} := by
  rw [vistaLevel]
theorem vistaLevel_zero_succ (v : History 0) (r : ℕ) : vistaLevel 0 v (r + 1) = ∅ := by
  rw [vistaLevel]
theorem vistaLevel_self (t : ℕ) (s : History t) : vistaLevel t s t = {s} := by
  cases t with
  | zero => exact vistaLevel_zero_zero s
  | succ t => rw [vistaLevel, dif_pos rfl]
theorem vistaLevel_of_lt (t : ℕ) (s : History t) (r : ℕ) (h : t < r) :
    vistaLevel t s r = ∅ := by
  induction t generalizing r with
  | zero =>
    obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact vistaLevel_zero_succ s r
  | succ t ih =>
    rw [vistaLevel_succ_of_ne t s r (by omega), ih _ r (by omega)]
    simp only [Finset.empty_union]
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hv
    rw [ih u r (by omega)] at hu
    simp at hu
theorem vistaLevel_of_lt_succ (t : ℕ) (s : History t) (r : ℕ) (h : r < t) :
    vistaLevel t s r = (vistaLevel t s (r + 1)).biUnion
      (fun w => insert (parent w) (redTails w).toFinset) := by
  induction t generalizing r with
  | zero => omega
  | succ t ih =>
    rw [vistaLevel_succ_of_ne t s r (by omega)]
    by_cases hrt : r = t
    · subst hrt
      rw [vistaLevel_self, vistaLevel_self]
      simp only [vistaLevel_self, Finset.biUnion_singleton_eq_self, Finset.singleton_biUnion,
        Finset.insert_eq]
    · rw [vistaLevel_succ_of_ne t s (r + 1) (by omega), ih (parent s) r (by omega)]
      rw [Finset.union_biUnion, Finset.biUnion_biUnion]
      congr 1
      apply Finset.biUnion_congr rfl
      intro u _
      exact ih u r (by omega)
theorem parent_mem_vistaLevel (t : ℕ) (s : History t) (r : ℕ) (w : History (r + 1))
    (hw : w ∈ vistaLevel t s (r + 1)) : parent w ∈ vistaLevel t s r := by
  have hlt : r < t := by
    by_contra hc
    rw [vistaLevel_of_lt t s (r + 1) (by omega)] at hw
    simp at hw
  rw [vistaLevel_of_lt_succ t s r hlt]
  exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_self _ _⟩
theorem redTail_mem_vistaLevel (t : ℕ) (s : History t) (r : ℕ) (w : History (r + 1))
    (hw : w ∈ vistaLevel t s (r + 1)) (u : History r) (hu : u ∈ redTails w) :
    u ∈ vistaLevel t s r := by
  have hlt : r < t := by
    by_contra hc
    rw [vistaLevel_of_lt t s (r + 1) (by omega)] at hw
    simp at hw
  rw [vistaLevel_of_lt_succ t s r hlt]
  exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hu)⟩
theorem vistaLevel_nonempty (t : ℕ) (s : History t) (r : ℕ) (h : r ≤ t) :
    (vistaLevel t s r).Nonempty := by
  induction t generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    rw [vistaLevel_zero_zero]; exact Finset.singleton_nonempty _
  | succ t ih =>
    by_cases hr : r = t + 1
    · subst hr; rw [vistaLevel_self]; exact Finset.singleton_nonempty _
    · rw [vistaLevel_succ_of_ne t s r hr]
      exact (ih (parent s) r (by omega)).mono Finset.subset_union_left
theorem mem_childrenIn {t : ℕ} (s : History t) (i : ℕ) (u : History i) (v : History (i + 1)) :
    v ∈ childrenIn s i u ↔ v ∈ vistaLevel t s (i + 1) ∧ parent v = u := by
  simp [childrenIn]
variable {n : ℕ} (G : NetworkModel n)
@[simp] theorem parent_history (r : ℕ) (y : Fin n) :
    parent (history G (r + 1) y) = history G r y := by
  rfl
@[simp] theorem outLabel_history (r : ℕ) (y : Fin n) :
    outLabel (history G (r + 1) y) = outdegree G (r + 1) y := by
  rfl
@[simp] theorem redTails_history (r : ℕ) (y : Fin n) :
    redTails (history G (r + 1) y) =
      ∑ z : Fin n, Multiset.replicate (G.arcs (r + 1) z y) (history G r z) := by
  rfl
theorem redMult_history (r : ℕ) (u : History r) (y : Fin n) :
    redMult u (history G (r + 1) y) = ∑ z ∈ fiberOf G r u, G.arcs (r + 1) z y := by
  rw [redMult, redTails_history, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  rw [fiberOf, Finset.sum_filter]
theorem isLeaderNode_history (r : ℕ) (y : Fin n) :
    isLeaderNode (history G r y) = decide (y ∈ G.leaders) := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih
theorem mem_fiberOf (r : ℕ) (v : History r) (y : Fin n) :
    y ∈ fiberOf G r v ↔ history G r y = v := by
  simp [fiberOf]
theorem mem_historyLevel (r : ℕ) (v : History r) :
    v ∈ historyLevel G r ↔ ∃ y, history G r y = v := by
  simp [historyLevel]
theorem fiberOf_nonempty (r : ℕ) (v : History r) (hv : v ∈ historyLevel G r) :
    (fiberOf G r v).Nonempty := by
  obtain ⟨y, hy⟩ := (mem_historyLevel G r v).mp hv
  exact ⟨y, (mem_fiberOf G r v y).mpr hy⟩
theorem fiberOf_disjoint (r : ℕ) (v w : History r) (h : v ≠ w) :
    Disjoint (fiberOf G r v) (fiberOf G r w) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  rw [mem_fiberOf] at hy hy'
  exact h (hy.symm.trans hy')
theorem fiberOf_subset_parent (r : ℕ) (v : History (r + 1)) :
    fiberOf G (r + 1) v ⊆ fiberOf G r (parent v) := by
  intro y hy
  rw [mem_fiberOf] at hy ⊢
  rw [← hy]
  rfl
theorem fiberOf_eq_biUnion_children (r : ℕ) (u : History r) :
    fiberOf G r u = ((historyLevel G (r + 1)).filter (fun v => parent v = u)).biUnion
      (fiberOf G (r + 1)) := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_fiberOf, mem_historyLevel]
  constructor
  · intro hy
    exact ⟨history G (r + 1) y, ⟨⟨y, rfl⟩, by rw [parent_history, hy]⟩, rfl⟩
  · rintro ⟨v, ⟨_, hv⟩, hy⟩
    rw [← hv, ← hy, parent_history]
theorem anonymity_eq_sum_children (r : ℕ) (u : History r) :
    anonymity G r u = ∑ v ∈ (historyLevel G (r + 1)).filter (fun v => parent v = u),
      anonymity G (r + 1) v := by
  rw [anonymity, fiberOf_eq_biUnion_children, Finset.card_biUnion]
  · rfl
  · intro v _ w _ hvw
    exact fiberOf_disjoint G (r + 1) v w hvw
theorem sum_anonymity_historyLevel (r : ℕ) :
    ∑ v ∈ historyLevel G r, anonymity G r v = n := by
  rw [historyLevel]
  have := Finset.card_eq_sum_card_image (history G r) (Finset.univ : Finset (Fin n))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm
theorem sum_anonymity_leaders (r : ℕ) :
    ∑ v ∈ (historyLevel G r).filter (fun v => isLeaderNode v = true), anonymity G r v =
      G.leaders.card := by
  have hcard : ∑ v ∈ (historyLevel G r).filter (fun v => isLeaderNode v = true), anonymity G r v =
      (((historyLevel G r).filter (fun v => isLeaderNode v = true)).biUnion (fiberOf G r)).card := by
    rw [Finset.card_biUnion]
    · rfl
    · intro v _ w _ hvw
      exact fiberOf_disjoint G r v w hvw
  rw [hcard]
  congr 1
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_fiberOf, mem_historyLevel]
  constructor
  · rintro ⟨v, ⟨_, hl⟩, hy⟩
    rw [← hy, isLeaderNode_history] at hl
    simpa using hl
  · intro hy
    exact ⟨history G r y, ⟨⟨y, rfl⟩, by rw [isLeaderNode_history]; simpa using hy⟩, rfl⟩
theorem flow_balance (r : ℕ) (u : History r) :
    ∑ v ∈ historyLevel G (r + 1), redMult u v * anonymity G (r + 1) v =
      ∑ w ∈ (historyLevel G (r + 1)).filter (fun w => parent w = u),
        outLabel w * anonymity G (r + 1) w := by
  have hsum : ∀ (f : Fin n → ℕ), ∑ v ∈ historyLevel G (r + 1), ∑ y ∈ fiberOf G (r + 1) v, f y =
      ∑ y, f y := by
    intro f
    rw [historyLevel]
    exact Finset.sum_fiberwise_of_maps_to (fun y _ => Finset.mem_image_of_mem _ (Finset.mem_univ y)) f
  have hL : ∀ v ∈ historyLevel G (r + 1), redMult u v * anonymity G (r + 1) v =
      ∑ y ∈ fiberOf G (r + 1) v, ∑ z ∈ fiberOf G r u, G.arcs (r + 1) z y := by
    intro v _
    rw [anonymity, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro y hy
    rw [mem_fiberOf] at hy
    rw [← redMult_history, hy]
  rw [Finset.sum_congr rfl hL, hsum, Finset.sum_comm]
  have hR : ∀ w ∈ (historyLevel G (r + 1)).filter (fun w => parent w = u),
      outLabel w * anonymity G (r + 1) w = ∑ a ∈ fiberOf G (r + 1) w, outdegree G (r + 1) a := by
    intro w _
    rw [anonymity, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro y hy
    rw [mem_fiberOf] at hy
    rw [← hy, outLabel_history]
  rw [Finset.sum_congr rfl hR, ← Finset.sum_biUnion, ← fiberOf_eq_biUnion_children]
  · rfl
  · intro v _ w _ hvw
    exact fiberOf_disjoint G (r + 1) v w hvw
theorem arcs_between_fibers (r : ℕ) (u : History r) (v : History (r + 1)) :
    ∑ a ∈ fiberOf G r u, ∑ b ∈ fiberOf G (r + 1) v, G.arcs (r + 1) a b =
      redMult u v * anonymity G (r + 1) v := by
  rw [Finset.sum_comm, anonymity, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro y hy
  rw [mem_fiberOf] at hy
  rw [← redMult_history, hy]
theorem arcs_out_of_fiber (r : ℕ) (w : History (r + 1)) :
    ∑ a ∈ fiberOf G (r + 1) w, outdegree G (r + 1) a = outLabel w * anonymity G (r + 1) w := by
  rw [anonymity, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro y hy
  rw [mem_fiberOf] at hy
  rw [← hy, outLabel_history]
theorem mem_redTails_history (r : ℕ) (y : Fin n) (u : History r) :
    u ∈ redTails (history G (r + 1) y) ↔ ∃ z, 0 < G.arcs (r + 1) z y ∧ history G r z = u := by
  rw [redTails_history, Multiset.mem_sum]
  simp only [Finset.mem_univ, true_and, Multiset.mem_replicate]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, Nat.pos_of_ne_zero hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, Nat.pos_iff_ne_zero.mp hz, rfl⟩
theorem vistaLevel_history_subset (t : ℕ) (x : Fin n) (r : ℕ) :
    vistaLevel t (history G t x) r ⊆ historyLevel G r := by
  induction t generalizing x r with
  | zero =>
    cases r with
    | zero =>
      rw [vistaLevel_zero_zero]
      intro v hv
      rw [Finset.mem_singleton] at hv
      exact (mem_historyLevel G 0 v).mpr ⟨x, hv.symm⟩
    | succ r => rw [vistaLevel_zero_succ]; exact Finset.empty_subset _
  | succ t ih =>
    by_cases hr : r = t + 1
    · subst hr
      rw [vistaLevel_self]
      intro v hv
      rw [Finset.mem_singleton] at hv
      exact (mem_historyLevel G _ v).mpr ⟨x, hv.symm⟩
    · rw [vistaLevel_succ_of_ne t _ r hr]
      apply Finset.union_subset
      · exact ih x r
      · intro v hv
        obtain ⟨u, hu, hv⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨z, _, rfl⟩ := (mem_redTails_history G t x u).mp (Multiset.mem_toFinset.mp hu)
        exact ih z r hv
theorem agentLevel_subset_historyLevel (t : ℕ) (x : Fin n) (r : ℕ) :
    agentLevel G t x r ⊆ historyLevel G r := by
  exact vistaLevel_history_subset G t x r
theorem history_mem_agentLevel_self (t : ℕ) (x : Fin n) :
    history G t x ∈ agentLevel G t x t := by
  rw [agentLevel, vistaLevel_self]; exact Finset.mem_singleton_self _
theorem history_mem_agentLevel_of_le (t : ℕ) (x : Fin n) (r : ℕ) (h : r ≤ t) :
    history G r x ∈ agentLevel G t x r := by
  induction t generalizing x with
  | zero =>
    obtain rfl : r = 0 := by omega
    exact history_mem_agentLevel_self G 0 x
  | succ t ih =>
    by_cases hr : r = t + 1
    · subst hr; exact history_mem_agentLevel_self G _ x
    · rw [agentLevel, vistaLevel_succ_of_ne t _ r hr]
      exact Finset.mem_union_left _ (ih x (by omega))
theorem sender_mem_agentLevel (t : ℕ) (x : Fin n) (r : ℕ) (y z : Fin n)
    (hy : history G (r + 1) y ∈ agentLevel G t x (r + 1)) (hz : 0 < G.arcs (r + 1) z y) :
    history G r z ∈ agentLevel G t x r := by
  exact redTail_mem_vistaLevel t (history G t x) r _ hy _
    ((mem_redTails_history G r y _).mpr ⟨z, hz, rfl⟩)
theorem unionFibers_eq_univ_iff (t : ℕ) (x : Fin n) (r : ℕ) :
    IsFull G t x r ↔ unionFibers G r (agentLevel G t x r) = Finset.univ := by
  constructor
  · intro h
    rw [h]
    ext y
    simp only [unionFibers, Finset.mem_biUnion, mem_fiberOf, Finset.mem_univ, iff_true]
    exact ⟨history G r y, (mem_historyLevel G r _).mpr ⟨y, rfl⟩, rfl⟩
  · intro h
    apply Finset.Subset.antisymm (agentLevel_subset_historyLevel G t x r)
    intro v hv
    obtain ⟨y, rfl⟩ := (mem_historyLevel G r v).mp hv
    have hy : y ∈ unionFibers G r (agentLevel G t x r) := by rw [h]; exact Finset.mem_univ y
    simp only [unionFibers, Finset.mem_biUnion, mem_fiberOf] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    rw [hyw]; exact hw
theorem isFull_of_succ (t : ℕ) (x : Fin n) (r : ℕ) (hr : r + 1 ≤ t) (h : IsFull G t x (r + 1)) :
    IsFull G t x r := by
  rw [unionFibers_eq_univ_iff]
  apply Finset.eq_univ_of_forall
  intro y
  simp only [unionFibers, Finset.mem_biUnion, mem_fiberOf]
  refine ⟨history G r y, ?_, rfl⟩
  have hy : history G (r + 1) y ∈ agentLevel G t x (r + 1) := by
    rw [h]; exact (mem_historyLevel G _ _).mpr ⟨y, rfl⟩
  have := parent_mem_vistaLevel t (history G t x) r _ hy
  rwa [parent_history] at this
theorem childrenIn_eq_of_isFull (t : ℕ) (x : Fin n) (r : ℕ) (hr : r + 1 ≤ t)
    (h : IsFull G t x (r + 1)) (u : History r) :
    childrenIn (history G t x) r u = (historyLevel G (r + 1)).filter (fun v => parent v = u) := by
  unfold IsFull agentLevel at h
  rw [childrenIn, h]
theorem card_historyLevel_le (r : ℕ) : (historyLevel G r).card ≤ n := by
  rw [historyLevel]
  exact Finset.card_image_le.trans (by simp)
end ADCBasic
end AnonymousDirectedCounting.Exact
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace TESTL
open scoped Classical
open ADCBasic
theorem sum_succ_eq {t : ℕ} (s : History t) (r : ℕ) {β : Type} [AddCommMonoid β]
    (f : History (r + 1) → β) :
    ∑ v ∈ vistaLevel t s (r + 1), f v =
      ∑ u ∈ vistaLevel t s r, ∑ v ∈ childrenIn s r u, f v := by
  have hU : vistaLevel t s (r + 1) = (vistaLevel t s r).biUnion (childrenIn s r) := by
    ext v
    simp only [Finset.mem_biUnion, mem_childrenIn]
    constructor
    · intro hv; exact ⟨parent v, parent_mem_vistaLevel t s r v hv, hv, rfl⟩
    · rintro ⟨u, -, hv, -⟩; exact hv
  rw [hU, Finset.sum_biUnion]
  intro u _ u' _ huu'
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro v h1 h2
  rw [mem_childrenIn] at h1 h2
  exact huu' (h1.2.symm.trans h2.2)
theorem card_succ_eq {t : ℕ} (s : History t) (r : ℕ) :
    (vistaLevel t s (r + 1)).card = ∑ u ∈ vistaLevel t s r, (childrenIn s r u).card := by
  rw [Finset.card_eq_sum_ones, sum_succ_eq s r (fun _ => (1 : ℕ))]
  simp
theorem card_succ_ge {t : ℕ} (s : History t) (r : ℕ)
    (hch : ∀ u ∈ vistaLevel t s r, (childrenIn s r u).Nonempty)
    (hnf : ¬ IsFlatLevel s (r + 1)) :
    (vistaLevel t s r).card + 1 ≤ (vistaLevel t s (r + 1)).card := by
  simp only [IsFlatLevel] at hnf
  push Not at hnf
  obtain ⟨u0, hu0, hne⟩ := hnf
  have h2 : 2 ≤ (childrenIn s r u0).card := by
    have := (hch u0 hu0).card_pos; omega
  rw [card_succ_eq, ← Finset.add_sum_erase _ _ hu0]
  have : ∑ u ∈ (vistaLevel t s r).erase u0, 1 ≤
      ∑ u ∈ (vistaLevel t s r).erase u0, (childrenIn s r u).card :=
    Finset.sum_le_sum (fun u hu => (hch u (Finset.mem_of_mem_erase hu)).card_pos)
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu0] at this
  have hpos := Finset.card_pos.mpr ⟨u0, hu0⟩
  omega
theorem card_grow {t : ℕ} (s : History t) (h : ℕ) :
    ∀ k : ℕ, h ≤ k →
      (∀ r : ℕ, h ≤ r → r < k →
        (∀ u ∈ vistaLevel t s r, (childrenIn s r u).Nonempty) ∧ ¬ IsFlatLevel s (r + 1)) →
      (vistaLevel t s h).card + (k - h) ≤ (vistaLevel t s k).card := by
  intro k
  induction k with
  | zero => intro hk _; obtain rfl : h = 0 := by omega
            simp
  | succ k ih =>
    intro hk hyp
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · subst heq; simp
    · have h1 := ih (by omega) (fun r hr1 hr2 => hyp r hr1 (by omega))
      have h2 := card_succ_ge s k (hyp k (by omega) (by omega)).1 (hyp k (by omega) (by omega)).2
      omega
theorem blackAncestor_self (t : ℕ) (v : History t) : blackAncestor t v t = some v := by
  cases t with
  | zero => rfl
  | succ t => simp [blackAncestor]
theorem blackAncestor_succ_of_le (t : ℕ) (v : History (t + 1)) (r : ℕ) (h : r ≤ t) :
    blackAncestor (t + 1) v r = blackAncestor t (parent v) r := by
  simp only [blackAncestor]
  rw [dif_neg (by omega)]
theorem blackAncestor_mem {t : ℕ} (s : History t) (h : ℕ) :
    ∀ k : ℕ, h ≤ k → ∀ w ∈ vistaLevel t s k,
      ∃ v ∈ vistaLevel t s h, blackAncestor k w h = some v := by
  intro k
  induction k with
  | zero =>
    intro hk w hw
    obtain rfl : h = 0 := by omega
    exact ⟨w, hw, blackAncestor_self 0 w⟩
  | succ k ih =>
    intro hk w hw
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · subst heq; exact ⟨w, hw, blackAncestor_self _ w⟩
    · rw [blackAncestor_succ_of_le k w h (by omega)]
      exact ih (by omega) (parent w) (parent_mem_vistaLevel t s k w hw)
theorem blackAncestor_history {n : ℕ} (G : NetworkModel n) (y : Fin n) :
    ∀ t r : ℕ, r ≤ t → blackAncestor t (history G t y) r = some (history G r y) := by
  intro t
  induction t with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by omega
    rfl
  | succ t ih =>
    intro r hr
    rcases Nat.lt_or_ge r (t + 1) with h | h
    · rw [blackAncestor_succ_of_le _ _ _ (by omega), parent_history]
      exact ih r (by omega)
    · obtain rfl : r = t + 1 := by omega
      exact blackAncestor_self _ _
theorem sum_descendantCount {t : ℕ} (s : History t) (k h : ℕ) (hhk : h ≤ k) :
    ∑ v ∈ vistaLevel t s h, descendantCount s k h v = (vistaLevel t s k).card := by
  unfold descendantCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, -, hw, -⟩; exact hw
    · intro hw
      obtain ⟨v, hv, he⟩ := blackAncestor_mem s h k hhk w hw
      exact ⟨v, hv, hw, he⟩
  · intro v _ v' _ hvv'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hvv' (Option.some.inj (h1.2.symm.trans h2.2))
theorem descendantCount_le_anonymity {n : ℕ} (G : NetworkModel n) (t : ℕ) (x : Fin n)
    (k h : ℕ) (hhk : h ≤ k) (v : History h) :
    descendantCount (history G t x) k h v ≤ anonymity G h v := by
  unfold descendantCount anonymity
  set D := (vistaLevel t (history G t x) k).filter (fun w => blackAncestor k w h = some v)
  have hdisj : (D : Set (History k)).PairwiseDisjoint (fiberOf G k) := by
    intro w _ w' _ hww'
    exact fiberOf_disjoint G k w w' hww'
  calc D.card = ∑ w ∈ D, 1 := by simp
    _ ≤ ∑ w ∈ D, (fiberOf G k w).card := by
        apply Finset.sum_le_sum
        intro w hw
        have hw' : w ∈ agentLevel G t x k := (Finset.mem_filter.mp hw).1
        exact (fiberOf_nonempty G k w (agentLevel_subset_historyLevel G t x k hw')).card_pos
    _ = (D.biUnion (fiberOf G k)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (fiberOf G h v).card := by
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_biUnion] at hy
        obtain ⟨w, hw, hyw⟩ := hy
        rw [mem_fiberOf] at hyw ⊢
        have := (Finset.mem_filter.mp hw).2
        rw [← hyw, blackAncestor_history G y k h hhk] at this
        exact Option.some.inj this
theorem sum_nat {α : Type} (S : Finset α) (f : α → ℚ) (hf : ∀ a ∈ S, ∃ z : ℕ, f a = z) :
    ∃ z : ℕ, ∑ a ∈ S, f a = z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨z1, h1⟩ := hf a (Finset.mem_insert_self a S)
    obtain ⟨z2, h2⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    exact ⟨z1 + z2, by rw [Finset.sum_insert ha, h1, h2]; push_cast; ring⟩
theorem sum_int {α : Type} (S : Finset α) (f : α → ℚ) (hf : ∀ a ∈ S, ∃ z : ℤ, f a = z) :
    ∃ z : ℤ, ∑ a ∈ S, f a = z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨z1, h1⟩ := hf a (Finset.mem_insert_self a S)
    obtain ⟨z2, h2⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    exact ⟨z1 + z2, by rw [Finset.sum_insert ha, h1, h2]; push_cast; ring⟩
section Passes
variable {ell k m t h : ℕ} {s : History t} {b : (r : ℕ) → History r → ℚ}
theorem b_integral (hp : PassesStepsOneToFour ell k m s h b) :
    ∀ r : ℕ, r ≤ h → ∀ u ∈ vistaLevel t s r, ∃ z : ℕ, b r u = z := by
  have key : ∀ d r : ℕ, r + d = h → ∀ u ∈ vistaLevel t s r, ∃ z : ℕ, b r u = z := by
    intro d
    induction d with
    | zero =>
      intro r hr u hu
      subst hr
      obtain ⟨z, -, hz⟩ := hp.anchor_integral u hu
      exact ⟨z, hz⟩
    | succ d ih =>
      intro r hr u hu
      rw [hp.propagated r (by omega) u hu]
      apply sum_nat
      intro v hv
      exact ih (r + 1) (by omega) v ((mem_childrenIn s r u v).mp hv).1
  intro r hr
  exact key (h - r) r (by omega)
theorem b_total (hp : PassesStepsOneToFour ell k m s h b) :
    ∀ r : ℕ, r ≤ h → ∑ u ∈ vistaLevel t s r, b r u = m := by
  have key : ∀ d r : ℕ, r + d = h → ∑ u ∈ vistaLevel t s r, b r u = m := by
    intro d
    induction d with
    | zero => intro r hr; subst hr; exact hp.anchor_total
    | succ d ih =>
      intro r hr
      rw [← ih (r + 1) (by omega), sum_succ_eq]
      apply Finset.sum_congr rfl
      intro u hu
      exact hp.propagated r (by omega) u hu
  intro r hr
  exact key (h - r) r (by omega)
theorem b_leaders (hp : PassesStepsOneToFour ell k m s h b) :
    ∀ r : ℕ, r ≤ h →
      ∑ u ∈ (vistaLevel t s r).filter (fun v => isLeaderNode v = true), b r u = ell := by
  have key : ∀ d r : ℕ, r + d = h →
      ∑ u ∈ (vistaLevel t s r).filter (fun v => isLeaderNode v = true), b r u = ell := by
    intro d
    induction d with
    | zero => intro r hr; subst hr; exact hp.anchor_solves.2
    | succ d ih =>
      intro r hr
      rw [← ih (r + 1) (by omega), Finset.sum_filter, Finset.sum_filter, sum_succ_eq]
      apply Finset.sum_congr rfl
      intro u hu
      have hchild : ∀ v ∈ childrenIn s r u, isLeaderNode v = isLeaderNode u := by
        intro v hv
        have := ((mem_childrenIn s r u v).mp hv).2
        change isLeaderNode (parent v) = isLeaderNode u
        rw [this]
      by_cases hl : isLeaderNode u = true
      · rw [if_pos hl, hp.propagated r (by omega) u hu]
        apply Finset.sum_congr rfl
        intro v hv
        rw [if_pos ((hchild v hv).trans hl)]
      · rw [if_neg hl]
        symm
        apply Finset.sum_eq_zero
        intro v hv
        rw [if_neg (by rw [hchild v hv]; exact hl)]
  intro r hr
  exact key (h - r) r (by omega)
end Passes
section Credit
variable {n : ℕ} (G : NetworkModel n)
theorem fiberOf_leaderRoot : fiberOf G 0 leaderRoot = G.leaders := by
  ext y
  rw [mem_fiberOf]
  change (decide (y ∈ G.leaders) : Bool) = true ↔ _
  simp
theorem credit_int {t : ℕ} (x : Fin n) {ell k m h : ℕ} {b : (r : ℕ) → History r → ℚ}
    (hp : PassesStepsOneToFour ell k m (history G t x) h b) (r : ℕ) (hr : r ≤ h) :
    ∃ z : ℤ, totalCredit G t x b r = z := by
  apply sum_int
  intro v hv
  obtain ⟨z, hz⟩ := b_integral hp r hr v hv
  refine ⟨min ((anonymity G r v : ℤ) - 1) (z : ℤ), ?_⟩
  unfold credit
  rw [hz]
  push_cast
  rfl
theorem totalCredit_zero_le {t : ℕ} (x : Fin n) {k m h : ℕ} {b : (r : ℕ) → History r → ℚ}
    (hp : PassesStepsOneToFour G.leaders.card k m (history G t x) h b) :
    totalCredit G t x b 0 ≤ (m : ℚ) - 1 := by
  unfold totalCredit agentLevel
  set L := vistaLevel t (history G t x) 0
  rw [← Finset.sum_filter_add_sum_filter_not L (fun v => isLeaderNode v = true)]
  have hlead : L.filter (fun v => isLeaderNode v = true) = {leaderRoot} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hv⟩; exact hv
    · rintro rfl; exact ⟨hp.leader_visible, rfl⟩
  have htot := b_total hp 0 (by omega)
  have hl := b_leaders hp 0 (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not L (fun v => isLeaderNode v = true)] at htot
  rw [hlead] at htot hl ⊢
  simp only [Finset.sum_singleton] at htot hl ⊢
  have h1 : credit G b 0 leaderRoot ≤ (G.leaders.card : ℚ) - 1 := by
    unfold credit anonymity
    rw [fiberOf_leaderRoot]
    exact min_le_left _ _
  have h2 : ∑ v ∈ L.filter (fun v => ¬ isLeaderNode v = true), credit G b 0 v ≤
      ∑ v ∈ L.filter (fun v => ¬ isLeaderNode v = true), b 0 v :=
    Finset.sum_le_sum (fun v _ => min_le_right _ _)
  linarith
theorem totalCredit_anchor_le {t : ℕ} (hG : Admissible G) (x : Fin n) {k m h : ℕ}
    {b : (r : ℕ) → History r → ℚ}
    (hp : PassesStepsOneToFour G.leaders.card k m (history G t x) h b) (hmn : m ≠ n) :
    ∀ i : ℕ, i ≤ h → totalCredit G t x b i ≤ totalCredit G t x b 0 - i := by
  obtain ⟨hle, heq⟩ := credit_conservation G hG k m t x h b hp
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have hlt : totalCredit G t x b (i + 1) < totalCredit G t x b i :=
      lt_of_le_of_ne (hle i hi) (fun he => hmn (heq i hi he))
    obtain ⟨z1, hz1⟩ := credit_int G x hp (i + 1) hi
    obtain ⟨z2, hz2⟩ := credit_int G x hp i (by omega)
    rw [hz1, hz2] at hlt
    have hz : z1 + 1 ≤ z2 := by exact_mod_cast hlt
    have := ih (by omega)
    rw [hz1]; rw [hz2] at this
    push_cast
    have : ((z1 : ℚ) + 1 ≤ z2) := by exact_mod_cast hz
    linarith
theorem totalCredit_anchor_ge {t : ℕ} (x : Fin n) {ell k m h : ℕ}
    {b : (r : ℕ) → History r → ℚ}
    (hp : PassesStepsOneToFour ell k m (history G t x) h b)
    (h5 : ∀ v ∈ vistaLevel t (history G t x) h,
      (descendantCount (history G t x) k h v : ℚ) ≤ b h v) :
    ((vistaLevel t (history G t x) k).card : ℚ) - (vistaLevel t (history G t x) h).card ≤
      totalCredit G t x b h := by
  have hsum := sum_descendantCount (history G t x) k h hp.anchor_le
  have : ∑ v ∈ vistaLevel t (history G t x) h, ((descendantCount (history G t x) k h v : ℚ) - 1)
      ≤ totalCredit G t x b h := by
    unfold totalCredit agentLevel
    apply Finset.sum_le_sum
    intro v hv
    unfold credit
    apply le_min
    · have := descendantCount_le_anonymity G t x k h hp.anchor_le v
      have : (descendantCount (history G t x) k h v : ℚ) ≤ anonymity G h v := by exact_mod_cast this
      linarith
    · linarith [h5 v hv]
  rw [Finset.sum_sub_distrib] at this
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  have hc : (∑ v ∈ vistaLevel t (history G t x) h, (descendantCount (history G t x) k h v : ℚ)) =
      (vistaLevel t (history G t x) k).card := by exact_mod_cast hsum
  linarith
theorem card_after_anchor {t : ℕ} (s : History t) {ell k m h : ℕ}
    {b : (r : ℕ) → History r → ℚ} (hp : PassesStepsOneToFour ell k m s h b) :
    (vistaLevel t s h).card + (k - h) ≤ (vistaLevel t s k).card :=
  card_grow s h k hp.anchor_le (fun r hr1 hr2 =>
    ⟨hp.has_child r hr2, hp.anchor_last (r + 1) (by omega) (by omega)⟩)
theorem credit_sandwich {t : ℕ} (hG : Admissible G) (x : Fin n) {k m h : ℕ}
    {b : (r : ℕ) → History r → ℚ}
    (hp : PassesStepsOneToFour G.leaders.card k m (history G t x) h b)
    (h5 : ∀ v ∈ vistaLevel t (history G t x) h,
      (descendantCount (history G t x) k h v : ℚ) ≤ b h v) (hmn : m ≠ n) :
    ((vistaLevel t (history G t x) k).card : ℚ) - (vistaLevel t (history G t x) h).card ≤
      totalCredit G t x b h ∧
    totalCredit G t x b h ≤ (m : ℚ) - 1 - h ∧ k + 1 ≤ m := by
  have hge := totalCredit_anchor_ge G x hp h5
  have hle := totalCredit_anchor_le G hG x hp hmn h le_rfl
  have h0 := totalCredit_zero_le G x hp
  have hgrow := card_after_anchor (history G t x) hp
  have hhk := hp.anchor_le
  refine ⟨hge, by linarith, ?_⟩
  have : ((vistaLevel t (history G t x) h).card : ℚ) + ((k - h : ℕ) : ℚ) ≤
      (vistaLevel t (history G t x) k).card := by exact_mod_cast hgrow
  rw [Nat.cast_sub hhk] at this
  have : (k : ℚ) + 1 ≤ m := by linarith
  exact_mod_cast this
end Credit
section Accept
variable {n : ℕ} (G : NetworkModel n)
theorem isFull_of_large (hG : Admissible G) (t : ℕ) (x : Fin n) (r : ℕ) (hr : r ≤ t)
    (hn : n ≤ t - r + 1) : IsFull G t x r := by
  rw [unionFibers_eq_univ_iff]
  have := causal_support_growth G hG t x r hr
  rw [min_eq_left hn] at this
  apply Finset.eq_univ_of_card
  apply le_antisymm (Finset.card_le_univ _)
  simpa using this
theorem children_nonempty_of_full (t : ℕ) (x : Fin n) (r : ℕ) (hfull : IsFull G t x (r + 1))
    (u : History r) (hu : u ∈ vistaLevel t (history G t x) r) :
    (childrenIn (history G t x) r u).Nonempty := by
  obtain ⟨y, rfl⟩ := (mem_historyLevel G r u).mp (agentLevel_subset_historyLevel G t x r hu)
  refine ⟨history G (r + 1) y, (mem_childrenIn _ _ _ _).mpr ⟨?_, parent_history G r y⟩⟩
  have : history G (r + 1) y ∈ historyLevel G (r + 1) := (mem_historyLevel _ _ _).mpr ⟨y, rfl⟩
  unfold IsFull agentLevel at hfull
  rw [hfull]
  exact this
theorem card_level_le (t : ℕ) (x : Fin n) (r : ℕ) :
    (vistaLevel t (history G t x) r).card ≤ n :=
  (Finset.card_le_card (agentLevel_subset_historyLevel G t x r)).trans (card_historyLevel_le G r)
theorem visibleFlow_of_full (t : ℕ) (x : Fin n) (i : ℕ) (hi : i + 1 ≤ t)
    (hfull : IsFull G t x (i + 1)) :
    VisibleFlow ℚ (history G t x) (i + 1) (fun v => (anonymity G (i + 1) v : ℚ)) := by
  simp only [VisibleFlow]
  intro u _
  rw [childrenIn_eq_of_isFull G t x i hi hfull u]
  have hL : vistaLevel t (history G t x) (i + 1) = historyLevel G (i + 1) := hfull
  rw [hL]
  have := flow_balance G i u
  exact_mod_cast this
theorem flowSystem_of_full (t : ℕ) (x : Fin n) (r : ℕ) (hr1 : 1 ≤ r) (hrt : r ≤ t)
    (hfull : IsFull G t x r) :
    FlowSystem ℚ G.leaders.card (history G t x) r (fun v => (anonymity G r v : ℚ)) := by
  cases r with
  | zero => omega
  | succ i =>
    refine ⟨visibleFlow_of_full G t x i hrt hfull, ?_⟩
    have hL : vistaLevel t (history G t x) (i + 1) = historyLevel G (i + 1) := hfull
    rw [hL]
    simp only []
    exact_mod_cast sum_anonymity_leaders G (i + 1)
theorem flowSystem_cast {t : ℕ} (s : History t) (ell r : ℕ) (b : History r → ℚ)
    (hb : FlowSystem ℚ ell s r b) : FlowSystem ℝ ell s r (fun v => (b v : ℝ)) := by
  obtain ⟨h1, h2⟩ := hb
  refine ⟨?_, ?_⟩
  · cases r with
    | zero => trivial
    | succ i =>
      simp only [VisibleFlow] at h1 ⊢
      intro u hu
      have := congrArg (fun q : ℚ => (q : ℝ)) (h1 u hu)
      simpa using this
  · have := congrArg (fun q : ℚ => (q : ℝ)) h2
    simpa using this
theorem accept_of_full (hG : Admissible G) (t : ℕ) (x : Fin n) (k : ℕ) (hk : k ≤ t)
    (hfull : ∀ r ≤ k, IsFull G t x r)
    (hflat : ∃ r, 1 ≤ r ∧ r ≤ k ∧ IsFlatLevel (history G t x) r) :
    Accepts G.leaders.card k n (history G t x) := by
  let P : ℕ → Prop := fun r => 1 ≤ r ∧ IsFlatLevel (history G t x) r
  obtain ⟨r0, hr01, hr0k, hr0f⟩ := hflat
  have hPh : P (Nat.findGreatest P k) := Nat.findGreatest_spec hr0k ⟨hr01, hr0f⟩
  have hhk : Nat.findGreatest P k ≤ k := Nat.findGreatest_le k
  have hlast : ∀ r, Nat.findGreatest P k < r → r ≤ k → ¬ IsFlatLevel (history G t x) r :=
    fun r h1 h2 hf => Nat.findGreatest_is_greatest h1 h2 ⟨by omega, hf⟩
  generalize Nat.findGreatest P k = h at hPh hhk hlast
  obtain ⟨hh1, hhf⟩ := hPh
  refine ⟨h, fun r v => (anonymity G r v : ℚ), ?_, ?_⟩
  · refine
      { leader_visible := ?_
        node_bound := fun r _ => card_level_le G t x r
        has_child := fun r hr u hu => children_nonempty_of_full G t x r (hfull (r + 1) hr) u hu
        anchor_pos := hh1
        anchor_le := hhk
        anchor_flat := hhf
        anchor_last := hlast
        anchor_solves := flowSystem_of_full G t x h hh1 (by omega) (hfull h hhk)
        anchor_unique := ?_
        anchor_integral := ?_
        anchor_total := ?_
        propagated := ?_
        earlier_flow := ?_ }
    · obtain ⟨y, hy⟩ := hG.2.1
      have hL : vistaLevel t (history G t x) 0 = historyLevel G 0 := hfull 0 (Nat.zero_le _)
      rw [hL, mem_historyLevel]
      refine ⟨y, ?_⟩
      change (decide (y ∈ G.leaders) : Bool) = true
      simpa using hy
    · intro b' hb' v hv
      have hrec := flat_level_recovery G hG t x h hh1 (hfull h hhk) hhf
      have := hrec.2 (fun v => (b' v : ℝ)) (flowSystem_cast _ _ _ _ hb') v hv
      exact_mod_cast this
    · intro v hv
      refine ⟨anonymity G h v, ?_, rfl⟩
      exact (fiberOf_nonempty G h v (agentLevel_subset_historyLevel G t x h hv)).card_pos
    · have hL : vistaLevel t (history G t x) h = historyLevel G h := hfull h hhk
      rw [hL]
      exact_mod_cast sum_anonymity_historyLevel G h
    · intro r hr u _
      rw [childrenIn_eq_of_isFull G t x r (by omega) (hfull (r + 1) (by omega)) u]
      exact_mod_cast anonymity_eq_sum_children G r u
    · intro r hr1 hr2
      cases r with
      | zero => omega
      | succ i => exact visibleFlow_of_full G t x i (by omega) (hfull (i + 1) (by omega))
  · intro v _
    simp only []
    exact_mod_cast descendantCount_le_anonymity G t x k h hhk v
theorem exists_flat (t : ℕ) (x : Fin n) (k : ℕ) (hfull : ∀ r ≤ k, IsFull G t x r)
    (hbig : n < (vistaLevel t (history G t x) 0).card + k) :
    ∃ r, 1 ≤ r ∧ r ≤ k ∧ IsFlatLevel (history G t x) r := by
  by_contra hno
  have hno' : ∀ r, 1 ≤ r → r ≤ k → ¬ IsFlatLevel (history G t x) r :=
    fun r h1 h2 hf => hno ⟨r, h1, h2, hf⟩
  have := card_grow (history G t x) 0 k (Nat.zero_le _) (fun r _ hr =>
    ⟨fun u hu => children_nonempty_of_full G t x r (hfull (r + 1) (by omega)) u hu,
      hno' (r + 1) (by omega) (by omega)⟩)
  have hle := card_level_le G t x k
  omega
end Accept
theorem core_reject {n : ℕ} (G : NetworkModel n) (hG : Admissible G) (x : Fin n) (m : ℕ)
    (hmn : m < n) : ¬ Accepts G.leaders.card m m (history G (2 * m - 1) x) := by
  rintro ⟨h, b, hp, h5⟩
  have := (credit_sandwich G hG x hp h5 (by omega)).2.2
  omega
theorem core_accept {n : ℕ} (G : NetworkModel n) (hG : Admissible G) (x : Fin n) :
    Accepts G.leaders.card n n (history G (2 * n - 1) x) := by
  have hn : 1 ≤ n := hG.1
  have hfull : ∀ r ≤ n, IsFull G (2 * n - 1) x r := fun r hr =>
    isFull_of_large G hG _ x r (by omega) (by omega)
  apply accept_of_full G hG _ x n (by omega) hfull
  apply exists_flat G _ x n hfull
  have := (vistaLevel_nonempty (2 * n - 1) (history G (2 * n - 1) x) 0 (Nat.zero_le _)).card_pos
  omega
end TESTL
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact
theorem solution {n : ℕ} (G : NetworkModel n) (hG : Admissible G) (x : Fin n) :
    (∀ m : ℕ, G.leaders.card ≤ m → m < n →
      ¬ Accepts G.leaders.card m m (history G (2 * m - 1) x)) ∧
    Accepts G.leaders.card n n (history G (2 * n - 1) x) :=
  ⟨fun m h1 h2 => TESTL.core_reject G hG x m h2, TESTL.core_accept G hG x⟩
