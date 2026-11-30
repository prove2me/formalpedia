-- Prove2me | solution 1 for AnonymousDirectedCounting.Exact.flat_level_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:30:20.022049+00:00
-- url     : https://prove2.me/submissions/f04228de-d0bf-43df-8669-df82524fabc3

import Mathlib
import Definitions.hex_ce.hex_19.Def_AnonymousDirectedCounting_Exact_HistoryTree
set_option autoImplicit false
open scoped Classical
namespace AnonymousDirectedCounting.Exact
namespace L1Aux
theorem vistaLevel_empty : ∀ (t : ℕ) (s : History t) (r : ℕ), t < r → vistaLevel t s r = ∅
  | 0, s, 0, h => by omega
  | 0, s, r + 1, _ => by simp [vistaLevel]
  | t + 1, s, r, h => by
    rw [vistaLevel, dif_neg (by omega)]
    rw [vistaLevel_empty t (parent s) r (by omega), Finset.empty_union]
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hz
    rw [vistaLevel_empty t u r (by omega)] at hu
    simp at hu
theorem parent_mem_vistaLevel : ∀ (t : ℕ) (s : History t) (r : ℕ) (w : History (r + 1)),
    w ∈ vistaLevel t s (r + 1) → parent w ∈ vistaLevel t s r
  | 0, s, r, w, hw => by simp [vistaLevel] at hw
  | t + 1, s, r, w, hw => by
    by_cases hrt : r + 1 = t + 1
    · obtain rfl : r = t := by omega
      rw [vistaLevel, dif_pos rfl] at hw
      rw [Finset.mem_singleton] at hw
      subst hw
      have hne : ¬ r = r + 1 := by omega
      rw [vistaLevel, dif_neg hne]
      apply Finset.mem_union_left
      cases r with
      | zero => simp [vistaLevel]
      | succ r => rw [vistaLevel, dif_pos rfl]; exact Finset.mem_singleton_self _
    · rw [vistaLevel, dif_neg hrt] at hw
      have hne : ¬ r = t + 1 := by
        intro h
        subst h
        rcases Finset.mem_union.mp hw with h | h
        · exact absurd h (by
            rw [vistaLevel_empty t (parent s) (t + 1 + 1) (by omega)]; simp)
        · obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp h
          rw [vistaLevel_empty t u (t + 1 + 1) (by omega)] at hu; simp at hu
      rw [vistaLevel, dif_neg hne]
      rcases Finset.mem_union.mp hw with h | h
      · exact Finset.mem_union_left _ (parent_mem_vistaLevel t (parent s) r w h)
      · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, hu, parent_mem_vistaLevel t u r w hwu⟩)
variable {n : ℕ} (G : NetworkModel n)
theorem redMult_history (r : ℕ) (u : History r) (y : Fin n) :
    redMult u (history G (r + 1) y) = ∑ z ∈ fiberOf G r u, G.arcs (r + 1) z y := by
  show (∑ z : Fin n, Multiset.replicate (G.arcs (r + 1) z y) (history G r z)).count u = _
  rw [Multiset.count_sum', fiberOf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  rw [Multiset.count_replicate]
theorem isLeaderNode_history (r : ℕ) (y : Fin n) :
    isLeaderNode (history G r y) = decide (y ∈ G.leaders) := by
  induction r with
  | zero => rfl
  | succ r ih => exact ih
theorem sum_level_fibers {M : Type} [AddCommMonoid M] (r : ℕ) (g : Fin n → M) :
    ∑ v ∈ historyLevel G r, ∑ y ∈ fiberOf G r v, g y = ∑ y, g y := by
  unfold fiberOf historyLevel
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i)) g
theorem mul_anonymity (r : ℕ) (v : History r) (c : ℕ) :
    c * anonymity G r v = ∑ y ∈ fiberOf G r v, c := by
  rw [anonymity, Finset.sum_const, smul_eq_mul, mul_comm]
theorem flow_balance (r : ℕ) (u : History r) :
    ∑ v ∈ historyLevel G (r + 1), redMult u v * anonymity G (r + 1) v =
      ∑ w ∈ (historyLevel G (r + 1)).filter (fun w => parent w = u),
        outLabel w * anonymity G (r + 1) w := by
  have lhs : ∑ v ∈ historyLevel G (r + 1), redMult u v * anonymity G (r + 1) v =
      ∑ v ∈ historyLevel G (r + 1), ∑ y ∈ fiberOf G (r + 1) v,
        redMult u (history G (r + 1) y) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_anonymity]
    apply Finset.sum_congr rfl
    intro y hy
    rw [fiberOf, Finset.mem_filter] at hy
    rw [hy.2]
  have rhs : ∑ w ∈ (historyLevel G (r + 1)).filter (fun w => parent w = u),
        outLabel w * anonymity G (r + 1) w =
      ∑ v ∈ historyLevel G (r + 1), ∑ y ∈ fiberOf G (r + 1) v,
        (if history G r y = u then outdegree G (r + 1) y else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs with hp
    · rw [mul_anonymity]
      apply Finset.sum_congr rfl
      intro y hy
      rw [fiberOf, Finset.mem_filter] at hy
      have h1 : parent (history G (r + 1) y) = history G r y := rfl
      have h2 : outLabel (history G (r + 1) y) = outdegree G (r + 1) y := rfl
      rw [← hy.2] at hp ⊢
      rw [h1] at hp
      rw [if_pos hp, h2]
    · symm
      apply Finset.sum_eq_zero
      intro y hy
      rw [fiberOf, Finset.mem_filter] at hy
      have h1 : parent (history G (r + 1) y) = history G r y := rfl
      rw [if_neg]
      rw [← hy.2, h1] at hp
      exact hp
  rw [lhs, rhs, sum_level_fibers, sum_level_fibers]
  simp_rw [redMult_history]
  rw [Finset.sum_comm]
  rw [fiberOf, Finset.sum_filter]
  rfl
theorem sum_anonymity_leaders (r : ℕ) :
    ∑ v ∈ (historyLevel G r).filter (fun v => isLeaderNode v = true), anonymity G r v =
      G.leaders.card := by
  rw [Finset.sum_filter]
  have : ∀ v ∈ historyLevel G r, (if isLeaderNode v = true then anonymity G r v else 0) =
      ∑ y ∈ fiberOf G r v, (if y ∈ G.leaders then 1 else 0) := by
    intro v _
    split_ifs with h
    · rw [anonymity, Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro y hy
      rw [fiberOf, Finset.mem_filter] at hy
      rw [← hy.2, isLeaderNode_history] at h
      simp at h
      simp [h]
    · symm
      apply Finset.sum_eq_zero
      intro y hy
      rw [fiberOf, Finset.mem_filter] at hy
      rw [← hy.2, isLeaderNode_history] at h
      simp at h
      simp [h]
  rw [Finset.sum_congr rfl this, sum_level_fibers]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext y; simp
theorem anonymity_pos (r : ℕ) (v : History r) (hv : v ∈ historyLevel G r) :
    0 < anonymity G r v := by
  rw [historyLevel, Finset.mem_image] at hv
  obtain ⟨y, _, rfl⟩ := hv
  apply Finset.card_pos.mpr
  exact ⟨y, by simp [fiberOf]⟩
end L1Aux
open L1Aux in
theorem flat_level_recovery_aux {n : ℕ} (G : NetworkModel n) (hG : Admissible G)
    (t : ℕ) (x : Fin n) (r : ℕ) (hr : 1 ≤ r)
    (hfull : IsFull G t x r) (hflat : IsFlatLevel (history G t x) r) :
    FlowSystem ℝ G.leaders.card (history G t x) r (fun v => (anonymity G r v : ℝ)) ∧
      ∀ b : History r → ℝ, FlowSystem ℝ G.leaders.card (history G t x) r b →
        ∀ v ∈ agentLevel G t x r, b v = (anonymity G r v : ℝ) := by
  obtain ⟨i, rfl⟩ : ∃ i, r = i + 1 := ⟨r - 1, by omega⟩
  set s := history G t x with hs
  have hL : vistaLevel t s (i + 1) = historyLevel G (i + 1) := hfull
  have hch : ∀ u, childrenIn s i u = (historyLevel G (i + 1)).filter (fun v => parent v = u) := by
    intro u; unfold childrenIn; rw [hL]
  have hleadA : ∑ v ∈ (vistaLevel t s (i + 1)).filter (fun v => isLeaderNode v = true),
      (anonymity G (i + 1) v : ℝ) = (G.leaders.card : ℝ) := by
    rw [hL]; exact_mod_cast sum_anonymity_leaders G (i + 1)
  have hflowA : VisibleFlow ℝ s (i + 1) (fun v => (anonymity G (i + 1) v : ℝ)) := by
    intro u _
    rw [hL, hch]
    have := flow_balance G i u
    beta_reduce
    exact_mod_cast this
  refine ⟨⟨hflowA, hleadA⟩, ?_⟩
  intro b ⟨hflowB, hleadB⟩ v hv
  set a : History (i + 1) → ℝ := fun v => (anonymity G (i + 1) v : ℝ) with ha
  have hapos : ∀ v ∈ vistaLevel t s (i + 1), 0 < a v := by
    intro v hv; rw [hL] at hv; simp only [ha]; exact_mod_cast anonymity_pos G (i + 1) v hv
  have hne : (vistaLevel t s (i + 1)).Nonempty := by
    rw [hL]; exact ⟨history G (i + 1) x, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨vs, hvs, hmax⟩ := Finset.exists_max_image _ (fun v => b v / a v) hne
  set lam := b vs / a vs with hlam
  set w : History (i + 1) → ℝ := fun v => lam * a v - b v with hw
  have hwnn : ∀ v ∈ vistaLevel t s (i + 1), 0 ≤ w v := by
    intro v hv
    have h1 := hmax v hv
    have h2 := hapos v hv
    simp only [hw]
    rw [div_le_iff₀ h2] at h1
    linarith
  have hwvs : w vs = 0 := by
    simp only [hw, hlam]
    rw [div_mul_cancel₀ _ (hapos vs hvs).ne']; ring
  have hflowW : ∀ u ∈ vistaLevel t s i,
      ∑ v ∈ vistaLevel t s (i + 1), (redMult u v : ℝ) * w v =
        ∑ c ∈ childrenIn s i u, (outLabel c : ℝ) * w c := by
    intro u hu
    have e1 := hflowA u hu
    have e2 := hflowB u hu
    simp only [hw, mul_sub, Finset.sum_sub_distrib]
    have : ∀ (S : Finset (History (i + 1))) (f : History (i + 1) → ℝ),
        ∑ v ∈ S, f v * (lam * a v) = lam * ∑ v ∈ S, f v * a v := by
      intro S f; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; ring
    rw [this, this]
    simp only [ha] at e1 ⊢
    rw [e1, e2]
  have hclosed : ∀ (p q : Fin n), w (history G (i + 1) p) = 0 → 0 < G.arcs (i + 1) p q →
      w (history G (i + 1) q) = 0 := by
    intro p q hp hpq
    set v0 := history G (i + 1) p
    have hv0 : v0 ∈ vistaLevel t s (i + 1) := by
      rw [hL]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hu : parent v0 ∈ vistaLevel t s i := parent_mem_vistaLevel t s i v0 hv0
    have hc : childrenIn s i (parent v0) = {v0} := by
      have h1 : (childrenIn s i (parent v0)).card = 1 := hflat (parent v0) hu
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
      have : v0 ∈ childrenIn s i (parent v0) := by
        unfold childrenIn; exact Finset.mem_filter.mpr ⟨hv0, rfl⟩
      rw [hc, Finset.mem_singleton] at this
      rw [hc, this]
    have e := hflowW (parent v0) hu
    rw [hc, Finset.sum_singleton, hp, mul_zero] at e
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv =>
      mul_nonneg (Nat.cast_nonneg _) (hwnn v hv))).mp e
    have hq : history G (i + 1) q ∈ vistaLevel t s (i + 1) := by
      rw [hL]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have := hterm _ hq
    have hmu : 0 < redMult (parent v0) (history G (i + 1) q) := by
      rw [redMult_history]
      have hpf : p ∈ fiberOf G i (parent v0) := by
        simp [fiberOf, v0]; rfl
      exact lt_of_lt_of_le hpq (Finset.single_le_sum (f := fun z => G.arcs (i + 1) z q) (fun _ _ => Nat.zero_le _) hpf)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (by exact_mod_cast hmu.ne')
    · exact h
  have hall : ∀ q : Fin n, w (history G (i + 1) q) = 0 := by
    set S := Finset.univ.filter (fun q : Fin n => w (history G (i + 1) q) = 0)
    have hSne : S.Nonempty := by
      have := hvs; rw [hL, historyLevel, Finset.mem_image] at this
      obtain ⟨p, _, hp⟩ := this
      exact ⟨p, by simp [S, hp, hwvs]⟩
    by_contra hcon
    push Not at hcon
    have hSu : S ≠ Finset.univ := by
      obtain ⟨q, hq⟩ := hcon
      intro h; have : q ∈ S := by rw [h]; exact Finset.mem_univ q
      simp [S] at this; exact hq this
    have hpos := hG.2.2 (i + 1) (by omega) S hSne hSu
    obtain ⟨p, hp, hp2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨q, hq, hq2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp2
    replace hq2 : 0 < G.arcs (i + 1) p q := Nat.pos_of_ne_zero hq2
    have hpS : w (history G (i + 1) p) = 0 := by simpa [S] using hp
    have := hclosed p q hpS hq2
    simp [S] at hq
    exact hq this
  have hprop : ∀ v ∈ vistaLevel t s (i + 1), b v = lam * a v := by
    intro v hv
    rw [hL, historyLevel, Finset.mem_image] at hv
    obtain ⟨q, _, rfl⟩ := hv
    have := hall q
    simp only [hw] at this
    linarith
  have hlampos : (G.leaders.card : ℝ) ≠ 0 := by
    have := Finset.card_pos.mpr hG.2.1; exact_mod_cast this.ne'
  have hlam1 : lam = 1 := by
    have e : ∑ v ∈ (vistaLevel t s (i + 1)).filter (fun v => isLeaderNode v = true), b v =
        lam * ∑ v ∈ (vistaLevel t s (i + 1)).filter (fun v => isLeaderNode v = true), a v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v hv
      exact hprop v (Finset.mem_filter.mp hv).1
    rw [hleadB] at e
    simp only [ha] at e
    rw [hleadA] at e
    have : (lam - 1) * (G.leaders.card : ℝ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hlampos
  rw [hprop v hv, hlam1, one_mul]
end AnonymousDirectedCounting.Exact
open AnonymousDirectedCounting.Exact in
theorem solution {n : ℕ} (G : NetworkModel n) (hG : Admissible G)
    (t : ℕ) (x : Fin n) (r : ℕ) (hr : 1 ≤ r)
    (hfull : IsFull G t x r) (hflat : IsFlatLevel (history G t x) r) :
    FlowSystem ℝ G.leaders.card (history G t x) r (fun v => (anonymity G r v : ℝ)) ∧
      ∀ b : History r → ℝ, FlowSystem ℝ G.leaders.card (history G t x) r b →
        ∀ v ∈ agentLevel G t x r, b v = (anonymity G r v : ℝ) :=
  flat_level_recovery_aux G hG t x r hr hfull hflat
