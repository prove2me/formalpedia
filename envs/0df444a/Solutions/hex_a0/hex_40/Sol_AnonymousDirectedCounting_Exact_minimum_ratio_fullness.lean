-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.minimum_ratio_fullness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:53:40.774119+00:00
-- url     : https://prove2.me/submissions/d1bcf96b-6bbd-4db0-819e-8e269fec321e

import Mathlib
import Definitions.hex_73.hex_24.Def_AnonymousDirectedCounting_Exact_CandidateTest
set_option autoImplicit false
namespace AnonymousDirectedCounting.Exact
namespace L234
open scoped Classical
theorem vistaLevel_self : ∀ (t : ℕ) (s : History t), vistaLevel t s t = {s}
  | 0, s => rfl
  | t + 1, s => by unfold vistaLevel; rw [dif_pos rfl]
theorem vistaLevel_of_lt : ∀ (t : ℕ) (s : History t) (r : ℕ), t < r → vistaLevel t s r = ∅
  | 0, s, r, h => by
    cases r with
    | zero => omega
    | succ r => rfl
  | t + 1, s, r, h => by
    unfold vistaLevel
    rw [dif_neg (by omega)]
    rw [vistaLevel_of_lt t (parent s) r (by omega)]
    simp only [Finset.empty_union]
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨u, _, hu⟩ := hv
    rw [vistaLevel_of_lt t u r (by omega)] at hu
    simp at hu
theorem parent_mem_vistaLevel : ∀ (t : ℕ) (s : History t) (r : ℕ) (w : History (r + 1)),
    w ∈ vistaLevel t s (r + 1) → parent w ∈ vistaLevel t s r
  | 0, s, r, w, hw => by simp [vistaLevel] at hw
  | t + 1, s, r, w, hw => by
    by_cases hrt : r = t + 1
    · subst hrt
      rw [vistaLevel_of_lt _ _ _ (by omega)] at hw
      simp at hw
    unfold vistaLevel at hw
    by_cases hr : r + 1 = t + 1
    · have hrt : r = t := by omega
      subst hrt
      rw [dif_pos rfl] at hw
      simp only [Finset.mem_singleton] at hw
      subst hw
      unfold vistaLevel
      rw [dif_neg (by omega)]
      apply Finset.mem_union_left
      rw [vistaLevel_self]
      simp
    · rw [dif_neg hr] at hw
      unfold vistaLevel
      rw [dif_neg hrt]
      rcases Finset.mem_union.mp hw with h1 | h1
      · exact Finset.mem_union_left _ (parent_mem_vistaLevel t (parent s) r w h1)
      · apply Finset.mem_union_right
        rw [Finset.mem_biUnion] at h1 ⊢
        obtain ⟨u, hu, hwu⟩ := h1
        exact ⟨u, hu, parent_mem_vistaLevel t u r w hwu⟩
variable {n : ℕ} (G : NetworkModel n)
theorem parent_history (r : ℕ) (y : Fin n) :
    parent (history G (r + 1) y) = history G r y := rfl
theorem outLabel_history (r : ℕ) (y : Fin n) :
    outLabel (history G (r + 1) y) = outdegree G (r + 1) y := rfl
theorem redTails_history (r : ℕ) (y : Fin n) :
    redTails (history G (r + 1) y) =
      ∑ z : Fin n, Multiset.replicate (G.arcs (r + 1) z y) (history G r z) := rfl
theorem redMult_history (r : ℕ) (u : History r) (y : Fin n) :
    redMult u (history G (r + 1) y) = ∑ z ∈ fiberOf G r u, G.arcs (r + 1) z y := by
  unfold redMult
  rw [redTails_history, Multiset.count_sum']
  unfold fiberOf
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [Multiset.count_replicate]
theorem isLeaderNode_history : ∀ (r : ℕ) (y : Fin n),
    isLeaderNode (history G r y) = decide (y ∈ G.leaders)
  | 0, y => rfl
  | r + 1, _y => isLeaderNode_history r _y
theorem mem_fiberOf (r : ℕ) (v : History r) (y : Fin n) :
    y ∈ fiberOf G r v ↔ history G r y = v := by
  simp [fiberOf]
theorem fiberOf_subset_parent (r : ℕ) (v : History (r + 1)) :
    fiberOf G (r + 1) v ⊆ fiberOf G r (parent v) := by
  intro y hy
  rw [mem_fiberOf] at hy ⊢
  rw [← hy]; rfl
theorem fiberOf_disjoint (r : ℕ) (v w : History r) (h : v ≠ w) :
    Disjoint (fiberOf G r v) (fiberOf G r w) := by
  rw [Finset.disjoint_left]
  intro y hv hw
  rw [mem_fiberOf] at hv hw
  exact h (hv.symm.trans hw)
theorem agentLevel_subset : ∀ (t : ℕ) (x : Fin n) (r : ℕ) (v : History r),
    v ∈ vistaLevel t (history G t x) r → ∃ y, history G r y = v
  | 0, x, r, v, hv => by
    cases r with
    | zero =>
      simp only [vistaLevel, Finset.mem_singleton] at hv
      exact ⟨x, hv.symm⟩
    | succ r => simp [vistaLevel] at hv
  | t + 1, x, r, v, hv => by
    unfold vistaLevel at hv
    by_cases hr : r = t + 1
    · subst hr
      rw [dif_pos rfl] at hv
      simp only [Finset.mem_singleton] at hv
      exact ⟨x, hv.symm⟩
    · rw [dif_neg hr] at hv
      rcases Finset.mem_union.mp hv with h1 | h1
      · exact agentLevel_subset t x r v h1
      · rw [Finset.mem_biUnion] at h1
        obtain ⟨u, hu, hvu⟩ := h1
        have hu' : u ∈ redTails (history G (t + 1) x) := by simpa using hu
        rw [redTails_history] at hu'
        rw [Multiset.mem_sum] at hu'
        obtain ⟨z, -, hz⟩ := hu'
        have hzu : history G t z = u := (Multiset.eq_of_mem_replicate hz).symm
        subst hzu
        exact agentLevel_subset t z r v hvu
theorem fiberOf_nonempty_of_mem (t : ℕ) (x : Fin n) (r : ℕ) (v : History r)
    (hv : v ∈ agentLevel G t x r) : (fiberOf G r v).Nonempty := by
  obtain ⟨y, hy⟩ := agentLevel_subset G t x r v hv
  exact ⟨y, (mem_fiberOf G r v y).2 hy⟩
theorem anonymity_pos_of_mem (t : ℕ) (x : Fin n) (r : ℕ) (v : History r)
    (hv : v ∈ agentLevel G t x r) : 0 < anonymity G r v :=
  Finset.card_pos.2 (fiberOf_nonempty_of_mem G t x r v hv)
theorem card_unionFibers (r : ℕ) (A : Finset (History r)) :
    (unionFibers G r A).card = ∑ v ∈ A, anonymity G r v := by
  unfold unionFibers anonymity
  rw [Finset.card_biUnion]
  intro v _ w _ hvw
  exact fiberOf_disjoint G r v w hvw
theorem mem_childrenIn {t : ℕ} (s : History t) (i : ℕ) (u : History i) (v : History (i + 1)) :
    v ∈ childrenIn s i u ↔ v ∈ vistaLevel t s (i + 1) ∧ parent v = u := by
  simp [childrenIn]
theorem sum_anonymity_children_le {t : ℕ} (s : History t) (i : ℕ) (u : History i) :
    ∑ v ∈ childrenIn s i u, anonymity G (i + 1) v ≤ anonymity G i u := by
  rw [← card_unionFibers]
  apply Finset.card_le_card
  intro y hy
  unfold unionFibers at hy
  rw [Finset.mem_biUnion] at hy
  obtain ⟨v, hv, hyv⟩ := hy
  have := fiberOf_subset_parent G i v hyv
  rw [(mem_childrenIn s i u v).1 hv |>.2] at this
  exact this
end L234
end AnonymousDirectedCounting.Exact
namespace AnonymousDirectedCounting.Exact
namespace L234
open scoped Classical
variable {n : ℕ} (G : NetworkModel n)
theorem childrenIn_subset {t : ℕ} (s : History t) (i : ℕ) (u : History i) :
    childrenIn s i u ⊆ vistaLevel t s (i + 1) := by
  intro v hv; exact ((mem_childrenIn s i u v).1 hv).1
theorem b_pos (k m t : ℕ) (x : Fin n) (h : ℕ) (b : (r : ℕ) → History r → ℚ)
    (hpass : PassesStepsOneToFour G.leaders.card k m (history G t x) h b) :
    ∀ d r, r + d = h → ∀ v ∈ agentLevel G t x r, 0 < b r v := by
  have hk : h ≤ k := hpass.anchor_le
  intro d
  induction d with
  | zero =>
    intro r hr v hv
    simp only [Nat.add_zero] at hr
    subst hr
    obtain ⟨z, hz, hbz⟩ := hpass.anchor_integral v hv
    rw [hbz]; exact_mod_cast hz
  | succ d ih =>
    intro r hr v hv
    have hprop := hpass.propagated r (by omega) v hv
    obtain ⟨w, hw⟩ := hpass.has_child r (by omega) v hv
    rw [hprop]
    apply Finset.sum_pos
    · intro w' hw'
      exact ih (r + 1) (by omega) w' (childrenIn_subset _ r v hw')
    · exact ⟨w, hw⟩
theorem sum_unionFibers (r : ℕ) (A : Finset (History r)) (f : Fin n → ℚ) :
    ∑ a ∈ unionFibers G r A, f a = ∑ v ∈ A, ∑ a ∈ fiberOf G r v, f a := by
  unfold unionFibers
  rw [Finset.sum_biUnion]
  intro v _ w _ hvw
  exact fiberOf_disjoint G r v w hvw
theorem sum_out_fiber (r : ℕ) (w : History (r + 1)) :
    ∑ a ∈ fiberOf G (r + 1) w, (outdegree G (r + 1) a : ℚ) =
      (outLabel w : ℚ) * (anonymity G (r + 1) w : ℚ) := by
  have : ∀ a ∈ fiberOf G (r + 1) w, (outdegree G (r + 1) a : ℚ) = (outLabel w : ℚ) := by
    intro a ha
    rw [mem_fiberOf] at ha
    rw [← ha, outLabel_history]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, anonymity]
  ring
theorem arcs_fiber_fiber (r : ℕ) (q : History r) (w : History (r + 1)) :
    ∑ a ∈ fiberOf G r q, ∑ c ∈ fiberOf G (r + 1) w, (G.arcs (r + 1) a c : ℚ) =
      (redMult q w : ℚ) * (anonymity G (r + 1) w : ℚ) := by
  rw [Finset.sum_comm]
  have : ∀ c ∈ fiberOf G (r + 1) w, ∑ a ∈ fiberOf G r q, (G.arcs (r + 1) a c : ℚ) =
      (redMult q w : ℚ) := by
    intro c hc
    rw [mem_fiberOf] at hc
    rw [← hc, redMult_history]; push_cast; try rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, anonymity]
  ring
theorem visibleFlow_at (k m t : ℕ) (x : Fin n) (h : ℕ) (b : (r : ℕ) → History r → ℚ)
    (hpass : PassesStepsOneToFour G.leaders.card k m (history G t x) h b)
    (i : ℕ) (hi : i + 1 ≤ h) :
    ∀ u ∈ vistaLevel t (history G t x) i,
      ∑ v ∈ vistaLevel t (history G t x) (i + 1), (redMult u v : ℚ) * b (i + 1) v =
        ∑ w ∈ childrenIn (history G t x) i u, (outLabel w : ℚ) * b (i + 1) w := by
  rcases Nat.lt_or_ge (i + 1) h with hlt | hge
  · have := hpass.earlier_flow (i + 1) (by omega) hlt
    exact this
  · have heq : i + 1 = h := by omega
    have hs := hpass.anchor_solves
    subst heq
    exact hs.1
theorem lemma3 (hG : Admissible G)
    (k m t : ℕ) (x : Fin n) (h : ℕ) (b : (r : ℕ) → History r → ℚ)
    (hpass : PassesStepsOneToFour G.leaders.card k m (history G t x) h b)
    (i : ℕ) (hi : i + 1 ≤ h) (α : ℚ)
    (hα : IsLeast (ratio G b (i + 1) '' (agentLevel G t x (i + 1) : Set (History (i + 1)))) α)
    (hunion : unionFibers G i (parentsOf (minRatioNodes G t x b (i + 1) α)) =
      unionFibers G (i + 1) (minRatioNodes G t x b (i + 1) α)) :
    IsFull G t x (i + 1) ∧ ∀ v ∈ agentLevel G t x (i + 1), ratio G b (i + 1) v = α := by
  set s := history G t x with hs
  set L := agentLevel G t x (i + 1) with hL
  set D := minRatioNodes G t x b (i + 1) α with hD
  set Q := parentsOf D with hQ
  set S := unionFibers G (i + 1) D with hS
  have hLdef : L = vistaLevel t s (i + 1) := rfl
  have hbpos : ∀ v ∈ L, 0 < b (i + 1) v :=
    b_pos G k m t x h b hpass (h - (i + 1)) (i + 1) (by omega)
  have hDsub : D ⊆ L := Finset.filter_subset _ _
  have hmemD : ∀ v, v ∈ D ↔ v ∈ L ∧ ratio G b (i + 1) v = α := by
    intro v; simp [hD, minRatioNodes, hL]
  have hle : ∀ w ∈ L, α * b (i + 1) w ≤ (anonymity G (i + 1) w : ℚ) := by
    intro w hw
    have h1 : α ≤ ratio G b (i + 1) w := hα.2 ⟨w, hw, rfl⟩
    unfold ratio at h1
    rw [le_div_iff₀ (hbpos w hw)] at h1
    exact h1
  have heqD : ∀ v ∈ D, (anonymity G (i + 1) v : ℚ) = α * b (i + 1) v := by
    intro v hv
    obtain ⟨hvL, hr⟩ := (hmemD v).1 hv
    unfold ratio at hr
    rw [div_eq_iff (ne_of_gt (hbpos v hvL))] at hr
    rw [hr]; try ring
  have hQsub : ∀ q ∈ Q, q ∈ vistaLevel t s i := by
    intro q hq
    simp only [hQ, parentsOf, Finset.mem_image] at hq
    obtain ⟨v, hv, rfl⟩ := hq
    exact parent_mem_vistaLevel t s i v (hDsub hv)
  have hDbi : D = Q.biUnion (fun q => childrenIn s i q) := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_biUnion]
      refine ⟨parent w, ?_, ?_⟩
      · simp only [hQ, parentsOf, Finset.mem_image]; exact ⟨w, hw, rfl⟩
      · exact (mem_childrenIn s i _ w).2 ⟨hDsub hw, rfl⟩
    · intro hw
      rw [Finset.mem_biUnion] at hw
      obtain ⟨q, hq, hwq⟩ := hw
      obtain ⟨hwL, hpar⟩ := (mem_childrenIn s i q w).1 hwq
      obtain ⟨y, hy⟩ := fiberOf_nonempty_of_mem G t x (i + 1) w hwL
      have hyq : y ∈ fiberOf G i q := hpar ▸ fiberOf_subset_parent G i w hy
      have hyS : y ∈ unionFibers G i Q := by
        unfold unionFibers; rw [Finset.mem_biUnion]; exact ⟨q, hq, hyq⟩
      rw [hunion] at hyS
      rw [hS] at hyS; unfold unionFibers at hyS
      rw [Finset.mem_biUnion] at hyS
      obtain ⟨v, hv, hyv⟩ := hyS
      rw [mem_fiberOf] at hy hyv
      rw [← hy, hyv]; exact hv
  have hdisj : (Q : Set (History i)).PairwiseDisjoint (fun q => childrenIn s i q) := by
    intro q1 _ q2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne (((mem_childrenIn s i q1 w).1 h1).2.symm.trans ((mem_childrenIn s i q2 w).1 h2).2)
  set T : ℚ := ∑ a ∈ S, ∑ c : Fin n, (G.arcs (i + 1) a c : ℚ) with hT
  set UL := unionFibers G (i + 1) L with hUL
  set X : ℚ := ∑ q ∈ Q, ∑ w ∈ L, (redMult q w : ℚ) * (anonymity G (i + 1) w : ℚ) with hX
  have hT1 : T = ∑ v ∈ D, (outLabel v : ℚ) * (anonymity G (i + 1) v : ℚ) := by
    rw [hT, hS, sum_unionFibers]
    apply Finset.sum_congr rfl
    intro v _
    rw [← sum_out_fiber]
    apply Finset.sum_congr rfl
    intro a _
    unfold outdegree; push_cast; rfl
  have hT2 : T = α * ∑ q ∈ Q, ∑ w ∈ L, (redMult q w : ℚ) * b (i + 1) w := by
    rw [hT1]
    have : ∑ v ∈ D, (outLabel v : ℚ) * (anonymity G (i + 1) v : ℚ) =
        α * ∑ v ∈ D, (outLabel v : ℚ) * b (i + 1) v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv; rw [heqD v hv]; ring
    rw [this]
    congr 1
    rw [hDbi, Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro q hq
    exact (visibleFlow_at G k m t x h b hpass i hi q (hQsub q hq)).symm
  have hXle : α * ∑ q ∈ Q, ∑ w ∈ L, (redMult q w : ℚ) * b (i + 1) w ≤ X := by
    rw [hX, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w hw
    have := hle w hw
    have hμ : (0 : ℚ) ≤ redMult q w := by positivity
    nlinarith
  have hX2 : X = ∑ a ∈ S, ∑ c ∈ UL, (G.arcs (i + 1) a c : ℚ) := by
    rw [← hunion, sum_unionFibers, hX]
    apply Finset.sum_congr rfl
    intro q _
    rw [hUL]
    have : ∀ a, ∑ c ∈ unionFibers G (i + 1) L, (G.arcs (i + 1) a c : ℚ) =
        ∑ w ∈ L, ∑ c ∈ fiberOf G (i + 1) w, (G.arcs (i + 1) a c : ℚ) :=
      fun a => sum_unionFibers G (i + 1) L _
    simp_rw [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    exact (arcs_fiber_fiber G i q w).symm
  have hsplit : T = (∑ a ∈ S, ∑ c ∈ UL, (G.arcs (i + 1) a c : ℚ)) +
      ∑ a ∈ S, ∑ c ∈ Finset.univ \ UL, (G.arcs (i + 1) a c : ℚ) := by
    rw [hT, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hnonneg_out : 0 ≤ ∑ a ∈ S, ∑ c ∈ Finset.univ \ UL, (G.arcs (i + 1) a c : ℚ) := by
    positivity
  have hout0 : ∑ a ∈ S, ∑ c ∈ Finset.univ \ UL, (G.arcs (i + 1) a c : ℚ) = 0 := by
    linarith
  have hgap : ∑ q ∈ Q, ∑ w ∈ L, (redMult q w : ℚ) *
      ((anonymity G (i + 1) w : ℚ) - α * b (i + 1) w) = 0 := by
    have : ∑ q ∈ Q, ∑ w ∈ L, (redMult q w : ℚ) *
        ((anonymity G (i + 1) w : ℚ) - α * b (i + 1) w) =
        X - α * ∑ q ∈ Q, ∑ w ∈ L, (redMult q w : ℚ) * b (i + 1) w := by
      rw [hX, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _; ring
    rw [this]; linarith
  have hgap0 : ∀ q ∈ Q, ∀ w ∈ L, (redMult q w : ℚ) *
      ((anonymity G (i + 1) w : ℚ) - α * b (i + 1) w) = 0 := by
    have hnn : ∀ q ∈ Q, 0 ≤ ∑ w ∈ L, (redMult q w : ℚ) *
        ((anonymity G (i + 1) w : ℚ) - α * b (i + 1) w) := by
      intro q _
      apply Finset.sum_nonneg
      intro w hw
      have := hle w hw
      have hμ : (0 : ℚ) ≤ redMult q w := by positivity
      nlinarith
    intro q hq w hw
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hgap q hq
    have hnn2 : ∀ w ∈ L, 0 ≤ (redMult q w : ℚ) *
        ((anonymity G (i + 1) w : ℚ) - α * b (i + 1) w) := by
      intro w hw
      have := hle w hw
      have hμ : (0 : ℚ) ≤ redMult q w := by positivity
      nlinarith
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn2).1 h1 w hw
  have hclosed : ∀ a ∈ S, ∀ c, c ∉ S → G.arcs (i + 1) a c = 0 := by
    intro a ha c hc
    by_contra hne
    have hpos : 0 < G.arcs (i + 1) a c := Nat.pos_of_ne_zero hne
    by_cases hcU : c ∈ UL
    · unfold UL unionFibers at hcU
      rw [Finset.mem_biUnion] at hcU
      obtain ⟨w, hwL, hcw⟩ := hcU
      by_cases hwD : w ∈ D
      · apply hc
        rw [hS]; unfold unionFibers; rw [Finset.mem_biUnion]; exact ⟨w, hwD, hcw⟩
      · 
        have hrw : ratio G b (i + 1) w ≠ α := fun h' => hwD ((hmemD w).2 ⟨hwL, h'⟩)
        have hgt : α * b (i + 1) w < (anonymity G (i + 1) w : ℚ) := by
          rcases lt_or_eq_of_le (hle w hwL) with h' | h'
          · exact h'
          · exfalso; apply hrw
            unfold ratio; rw [← h']; field_simp [ne_of_gt (hbpos w hwL)]
        have haS : a ∈ unionFibers G i Q := by rw [hunion]; exact ha
        unfold unionFibers at haS
        rw [Finset.mem_biUnion] at haS
        obtain ⟨q, hq, haq⟩ := haS
        have hg := hgap0 q hq w hwL
        have hμ0 : (redMult q w : ℚ) = 0 := by
          rcases mul_eq_zero.1 hg with h' | h'
          · exact h'
          · exfalso; linarith
        have hμN : redMult q w = 0 := by exact_mod_cast hμ0
        rw [mem_fiberOf] at hcw
        rw [← hcw, redMult_history] at hμN
        have := (Finset.sum_eq_zero_iff.1 hμN) a haq
        omega
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)).1 hout0 a ha
      have hz2 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by positivity)).1 hzero c
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ c, hcU⟩)
      have : (G.arcs (i + 1) a c : ℚ) = 0 := hz2
      exact hne (by exact_mod_cast this)
  have hSne : S.Nonempty := by
    obtain ⟨⟨v, hvL, hvr⟩, _⟩ := hα
    have hvD : v ∈ D := (hmemD v).2 ⟨hvL, hvr⟩
    obtain ⟨y, hy⟩ := fiberOf_nonempty_of_mem G t x (i + 1) v hvL
    exact ⟨y, by rw [hS]; unfold unionFibers; rw [Finset.mem_biUnion]; exact ⟨v, hvD, hy⟩⟩
  have hSuniv : S = Finset.univ := by
    by_contra hne
    have hsc := hG.2.2 (i + 1) (by omega) S hSne hne
    have : ∑ a ∈ S, ∑ c ∈ Finset.univ \ S, G.arcs (i + 1) a c = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro c hc
      exact hclosed a ha c (Finset.mem_sdiff.1 hc).2
    omega
  have hcover : ∀ y : Fin n, history G (i + 1) y ∈ D := by
    intro y
    have hy : y ∈ S := by rw [hSuniv]; exact Finset.mem_univ y
    rw [hS] at hy; unfold unionFibers at hy
    rw [Finset.mem_biUnion] at hy
    obtain ⟨v, hv, hyv⟩ := hy
    rw [mem_fiberOf] at hyv
    rw [hyv]; exact hv
  refine ⟨?_, ?_⟩
  · unfold IsFull
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨y, hy⟩ := agentLevel_subset G t x (i + 1) v hv
      unfold historyLevel; rw [Finset.mem_image]; exact ⟨y, Finset.mem_univ _, hy⟩
    · intro v hv
      unfold historyLevel at hv
      rw [Finset.mem_image] at hv
      obtain ⟨y, _, rfl⟩ := hv
      exact hDsub (hcover y)
  · intro v hv
    obtain ⟨y, hy⟩ := agentLevel_subset G t x (i + 1) v hv
    have := hcover y
    rw [hy] at this
    exact ((hmemD v).1 this).2
end L234
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact in
theorem solution {n : ℕ} (G : NetworkModel n) (hG : Admissible G)
    (k m t : ℕ) (x : Fin n) (h : ℕ) (b : (r : ℕ) → History r → ℚ)
    (hpass : PassesStepsOneToFour G.leaders.card k m (history G t x) h b)
    (i : ℕ) (hi : i + 1 ≤ h) (α : ℚ)
    (hα : IsLeast (ratio G b (i + 1) '' (agentLevel G t x (i + 1) : Set (History (i + 1)))) α)
    (hunion : unionFibers G i (parentsOf (minRatioNodes G t x b (i + 1) α)) =
      unionFibers G (i + 1) (minRatioNodes G t x b (i + 1) α)) :
    IsFull G t x (i + 1) ∧ ∀ v ∈ agentLevel G t x (i + 1), ratio G b (i + 1) v = α :=
  L234.lemma3 G hG k m t x h b hpass i hi α hα hunion
