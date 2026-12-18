-- Prove2me | solution 1 for SimpleDynMech.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:01:40.923343+00:00
-- url     : https://prove2.me/submissions/0e33065e-34eb-41d5-a125-2ab1639f1e62

import Definitions.hex_10.hex_5a.Def_SimpleDynMech_Mechanism
import Definitions.hex_f7.hex_66.Def_SimpleDynMech_Subdifferential

open SimpleDynMech MeasureTheory Set Filter
private abbrev D := Icc (0 : ℝ) 1

private theorem truth {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v : ℝ} (hv : v ∈ D) :
    utility M t v = bidPayoff M t v v (utility M (t+1) v) := by
  unfold utility
  conv_lhs => rw [show m.T - t = (m.T - (t+1))+1 by omega, utilityAux]
  rw [show m.T - (m.T - (t+1) + 1) = t by omega]
  apply IsGreatest.csSup_eq
  exact ⟨⟨v,hv,rfl⟩, fun _ ⟨b,hb,e⟩ => e ▸ hi t ht v hv b hb⟩

private theorem bid_le {m : Market} (M : Mechanism m) (hi : IsIC M)
    {t : ℕ} (ht : t < m.T) {v b : ℝ} (hv : v ∈ D) (hb : b ∈ D) :
    bidPayoff M t v b (utility M (t+1) v) ≤ utility M t v := by
  rw [truth M hi ht hv]
  exact hi t ht v hv b hb

private theorem regular {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ) :
    ConvexOn ℝ D (utility M t) ∧
    ∀ x ∈ D, ∀ y ∈ D, x ≤ y →
      0 ≤ utility M t y - utility M t x ∧ utility M t y - utility M t x ≤ y-x := by
  by_cases ht : t < m.T
  · obtain ⟨hc,hs⟩ := regular M hi (t+1)
    constructor
    · refine ⟨convex_Icc .., ?_⟩
      intro x hx y hy a b ha hb hab
      let z := a • x + b • y
      have hz : z ∈ D := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
      have hc' := hc.2 hx hy ha hb hab
      change utility M (t+1) z ≤ a * _ + b * _ at hc'
      change utility M t z ≤ a * _ + b * _
      rw [truth M hi ht hz]
      have h₁ := mul_le_mul_of_nonneg_left (bid_le M hi ht hx hz) ha
      have h₂ := mul_le_mul_of_nonneg_left (bid_le M hi ht hy hz) hb
      have h₃ := mul_le_mul_of_nonneg_left hc' (sub_nonneg.mpr (M.r_mem t ht z hz).2)
      unfold bidPayoff at *
      have he : m.δ t * z * M.r t z = a * (m.δ t * x * M.r t z) + b * (m.δ t * y * M.r t z) := by dsimp [z]; ring
      rw [he]
      nlinarith only [h₁,h₂,h₃,congrArg (fun q : ℝ => q * M.p t z) hab]
    · intro x hx y hy hxy
      obtain ⟨hlo,hhi⟩ := hs x hx y hy hxy
      have h₁ := bid_le M hi ht hy hx
      have h₂ := bid_le M hi ht hx hy
      have ex := truth M hi ht hx
      have ey := truth M hi ht hy
      unfold bidPayoff at *
      constructor
      · nlinarith only [h₁,ex,mul_nonneg (mul_nonneg (m.δ_pos t ht).le (M.r_mem t ht x hx).1) (sub_nonneg.mpr hxy),
          mul_nonneg (sub_nonneg.mpr (M.r_mem t ht x hx).2) hlo]
      · nlinarith only [h₂,ey,mul_nonneg (mul_nonneg (sub_nonneg.mpr (m.δ_le_one t ht)) (M.r_mem t ht y hy).1) (sub_nonneg.mpr hxy),
          mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr (M.r_mem t ht y hy).2)]
  · have he : utility M t = fun _ => 0 := by
      funext v
      simp [utility, Nat.sub_eq_zero_of_le (by omega : m.T ≤ t), utilityAux]
    rw [he]
    exact ⟨convexOn_const 0 (convex_Icc ..), fun x _ y _ h => by simp [sub_nonneg.mpr h]⟩
termination_by m.T - t

private theorem ae_diff {m : Market} (M : Mechanism m) (hi : IsIC M) (t : ℕ) :
    ∀ᵐ x ∂volume, x ∈ Ioo (0:ℝ) 1 → DifferentiableAt ℝ (utility M t) x := by
  have hm : MonotoneOn (utility M t) D :=
    fun x hx y hy hxy => sub_nonneg.mp ((regular M hi t).2 x hx y hy hxy).1
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with x h hx
  exact (h (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)

theorem solution (m : Market) (M : Mechanism m) (hIC : IsIC M) :
    ∀ t < m.T,
      ConvexOn ℝ (Icc (0 : ℝ) 1) (utility M t) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ s ∈ subdiffIcc (utility M (t + 1)) v,
        m.δ t * M.r t v + (1 - M.r t v) * s ∈ subdiffIcc (utility M t) v) ∧
      (∀ᵐ v ∂(volume.restrict (Icc (0 : ℝ) 1)),
        DifferentiableAt ℝ (utility M t) v ∧ DifferentiableAt ℝ (utility M (t + 1)) v ∧
          deriv (utility M t) v = m.δ t * M.r t v + (1 - M.r t v) * deriv (utility M (t + 1)) v) := by
  intro t ht
  refine ⟨(regular M hIC t).1, ?_, ?_⟩
  · intro v hv s hs w hw
    have h := bid_le M hIC ht hw hv
    rw [truth M hIC ht hv]
    unfold bidPayoff at *
    nlinarith only [h,mul_le_mul_of_nonneg_left (hs w hw) (sub_nonneg.mpr (M.r_mem t ht v hv).2)]
  · rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_diff M hIC t,ae_diff M hIC (t+1)] with v h₁ h₂ hv
    specialize h₁ hv
    specialize h₂ hv
    refine ⟨h₁,h₂,?_⟩
    let g := fun w => utility M t w - bidPayoff M t w v (utility M (t+1) w)
    have hmin : IsLocalMin g v := by
      filter_upwards [Icc_mem_nhds hv.1 hv.2] with w hw
      change utility M t v - _ ≤ utility M t w - _
      rw [truth M hIC ht (Ioo_subset_Icc_self hv), sub_self]
      exact sub_nonneg.mpr (bid_le M hIC ht hw (Ioo_subset_Icc_self hv))
    have hd := h₁.hasDerivAt.sub (((((hasDerivAt_id v).const_mul (m.δ t)).mul_const (M.r t v)).sub_const (M.p t v)).add (h₂.hasDerivAt.const_mul (1-M.r t v)))
    have he := hmin.deriv_eq_zero
    change deriv _ v = 0 at he
    rw [show deriv g v = _ from hd.deriv] at he
    linarith
