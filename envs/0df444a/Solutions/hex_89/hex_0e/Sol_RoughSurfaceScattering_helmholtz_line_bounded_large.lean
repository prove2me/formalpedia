-- Prove2me | solution 1 for RoughSurfaceScattering.helmholtz_line_bounded_large
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T07:38:47.202157+00:00
-- url     : https://prove2.me/submissions/731cbbc8-f397-45e2-824a-0492278996e1

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



noncomputable def eθ (θ : ℝ) : R2 := pt (Real.cos θ) (Real.sin θ)
noncomputable def eθp (θ : ℝ) : R2 := pt (-Real.sin θ) (Real.cos θ)
noncomputable def Gp (p : R2) (ρ θ : ℝ) : R2 := p + ρ • eθ θ

lemma pt_lin (a b : ℝ) : pt a b = a • pt 1 0 + b • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma Gp_eq (p : R2) (ρ θ : ℝ) : Gp p ρ θ = p + pt (ρ * Real.cos θ) (ρ * Real.sin θ) := by
  simp only [Gp, eθ]; congr 1; ext i; fin_cases i <;> simp [pt]

lemma hasDerivAt_eθ (θ : ℝ) : HasDerivAt eθ (eθp θ) θ := by
  have e : eθ = fun θ => Real.cos θ • pt 1 0 + Real.sin θ • pt 0 1 := by
    funext θ; rw [eθ, pt_lin (Real.cos θ) (Real.sin θ)]
  rw [e, eθp, pt_lin (-Real.sin θ) (Real.cos θ)]
  have := ((Real.hasDerivAt_cos θ).smul_const (pt 1 0 : R2)).add
    ((Real.hasDerivAt_sin θ).smul_const (pt 0 1 : R2))
  exact this

lemma clm_eθ (L : R2 →L[ℝ] ℂ) (θ : ℝ) :
    L (eθ θ) = Real.cos θ • L (pt 1 0) + Real.sin θ • L (pt 0 1) := by
  rw [eθ, pt_lin (Real.cos θ) (Real.sin θ), map_add, map_smul, map_smul]

lemma clm_eθp (L : R2 →L[ℝ] ℂ) (θ : ℝ) :
    L (eθp θ) = (-Real.sin θ) • L (pt 1 0) + Real.cos θ • L (pt 0 1) := by
  rw [eθp, pt_lin (-Real.sin θ) (Real.cos θ), map_add, map_smul, map_smul]

/-- radial and angular components -/
noncomputable def Frad (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  Real.cos θ • P (Gp p ρ θ) + Real.sin θ • Q (Gp p ρ θ)
noncomputable def Fang (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  (-Real.sin θ) • P (Gp p ρ θ) + Real.cos θ • Q (Gp p ρ θ)
noncomputable def dRad (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  Frad P Q p ρ θ + ρ • (Real.cos θ • fderiv ℝ P (Gp p ρ θ) (eθ θ) +
    Real.sin θ • fderiv ℝ Q (Gp p ρ θ) (eθ θ))
noncomputable def dAng (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) : ℂ :=
  (-Real.cos θ) • P (Gp p ρ θ) + (-Real.sin θ) • Q (Gp p ρ θ) +
    ((-Real.sin θ) • fderiv ℝ P (Gp p ρ θ) (ρ • eθp θ) +
      Real.cos θ • fderiv ℝ Q (Gp p ρ θ) (ρ • eθp θ))

lemma dRad_add_dAng (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) :
    dRad P Q p ρ θ + dAng P Q p ρ θ =
      ρ • (fderiv ℝ P (Gp p ρ θ) (pt 1 0) + fderiv ℝ Q (Gp p ρ θ) (pt 0 1)) := by
  simp only [dRad, dAng, Frad, map_smul, clm_eθ, clm_eθp, Complex.real_smul]
  have hc : Complex.sin θ ^ 2 + Complex.cos θ ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  push_cast
  linear_combination (↑ρ * (fderiv ℝ P (Gp p ρ θ) (pt 1 0) + fderiv ℝ Q (Gp p ρ θ) (pt 0 1))) * hc

lemma hasDerivAt_rad (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ)
    (hP : DifferentiableAt ℝ P (Gp p ρ θ)) (hQ : DifferentiableAt ℝ Q (Gp p ρ θ)) :
    HasDerivAt (fun ρ => ρ • Frad P Q p ρ θ) (dRad P Q p ρ θ) ρ := by
  have hG : HasDerivAt (fun ρ => Gp p ρ θ) (eθ θ) ρ := by
    have := ((hasDerivAt_id ρ).smul_const (eθ θ)).const_add p
    simpa [Gp] using this
  have h1 := (hP.hasFDerivAt.comp_hasDerivAt ρ hG).const_smul (Real.cos θ)
  have h2 := (hQ.hasFDerivAt.comp_hasDerivAt ρ hG).const_smul (Real.sin θ)
  have h3 := (hasDerivAt_id ρ).smul (h1.add h2)
  refine h3.congr_deriv ?_
  simp only [dRad, Frad, id, one_smul, Function.comp_def, Pi.add_apply, Pi.smul_apply]
  abel

lemma hasDerivAt_ang (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ)
    (hP : DifferentiableAt ℝ P (Gp p ρ θ)) (hQ : DifferentiableAt ℝ Q (Gp p ρ θ)) :
    HasDerivAt (fun θ => Fang P Q p ρ θ) (dAng P Q p ρ θ) θ := by
  have hG : HasDerivAt (fun θ => Gp p ρ θ) (ρ • eθp θ) θ := by
    have := ((hasDerivAt_eθ θ).const_smul ρ).const_add p
    simpa [Gp] using this
  have h1 := (Real.hasDerivAt_sin θ).neg.smul (hP.hasFDerivAt.comp_hasDerivAt θ hG)
  have h2 := (Real.hasDerivAt_cos θ).smul (hQ.hasFDerivAt.comp_hasDerivAt θ hG)
  refine (h1.add h2).congr_deriv ?_
  simp only [dAng, Function.comp_def, neg_smul, Pi.neg_apply]
  abel

lemma continuous_eθ : Continuous eθ := by
  have : eθ = fun θ => Real.cos θ • pt 1 0 + Real.sin θ • pt 0 1 := by
    funext θ; rw [eθ, pt_lin (Real.cos θ) (Real.sin θ)]
  rw [this]; fun_prop

lemma continuous_eθp : Continuous eθp := by
  have : eθp = fun θ => (-Real.sin θ) • pt 1 0 + Real.cos θ • pt 0 1 := by
    funext θ; rw [eθp, pt_lin (-Real.sin θ) (Real.cos θ)]
  rw [this]; fun_prop

lemma continuous_Gp (p : R2) : Continuous fun q : ℝ × ℝ => Gp p q.1 q.2 := by
  unfold Gp
  exact continuous_const.add (continuous_fst.smul (continuous_eθ.comp continuous_snd))

section box
variable (P Q : R2 → ℂ) (p : R2) (U : Set R2) (hU : IsOpen U)
  (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
  (K : Set (ℝ × ℝ)) (hK : ∀ q ∈ K, Gp p q.1 q.2 ∈ U)
include hU hP hQ hK

lemma cont_dRad : ContinuousOn (fun q : ℝ × ℝ => dRad P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have dP := ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply
    (continuous_eθ.comp continuous_snd).continuousOn
  have dQ := ((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply
    (continuous_eθ.comp continuous_snd).continuousOn
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  have c1 : ContinuousOn (fun q : ℝ × ℝ => q.1) K := by fun_prop
  unfold dRad Frad
  exact ((cc.smul cP).add (cs.smul cQ)).add (c1.smul ((cc.smul dP).add (cs.smul dQ)))

lemma cont_dAng : ContinuousOn (fun q : ℝ × ℝ => dAng P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have he : ContinuousOn (fun q : ℝ × ℝ => q.1 • eθp q.2) K :=
    (continuous_fst.smul (continuous_eθp.comp continuous_snd)).continuousOn
  have dP := ((hP.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply he
  have dQ := ((hQ.continuousOn_fderiv_of_isOpen hU le_rfl).comp hG hK).clm_apply he
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  unfold dAng
  exact ((cc.neg.smul cP).add (cs.neg.smul cQ)).add ((cs.neg.smul dP).add (cc.smul dQ))

lemma cont_Frad : ContinuousOn (fun q : ℝ × ℝ => Frad P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  unfold Frad
  exact (cc.smul cP).add (cs.smul cQ)

lemma cont_Fang : ContinuousOn (fun q : ℝ × ℝ => Fang P Q p q.1 q.2) K := by
  have hG := (continuous_Gp p).continuousOn (s := K)
  have cP := hP.continuousOn.comp hG hK
  have cQ := hQ.continuousOn.comp hG hK
  have cc : ContinuousOn (fun q : ℝ × ℝ => Real.cos q.2) K := by fun_prop
  have cs : ContinuousOn (fun q : ℝ × ℝ => Real.sin q.2) K := by fun_prop
  unfold Fang
  exact (cs.neg.smul cP).add (cc.smul cQ)
end box

lemma polar_box (P Q : R2 → ℂ) (p : R2) (U : Set R2) (hU : IsOpen U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) (a b α β : ℝ) (hab : a ≤ b) (hαβ : α ≤ β)
    (hK : ∀ q ∈ Icc a b ×ˢ Icc α β, Gp p q.1 q.2 ∈ U) :
    ∫ q in Icc a b ×ˢ Icc α β,
        q.1 • (fderiv ℝ P (Gp p q.1 q.2) (pt 1 0) + fderiv ℝ Q (Gp p q.1 q.2) (pt 0 1)) =
      (∫ θ in α..β, (b • Frad P Q p b θ - a • Frad P Q p a θ)) +
        ∫ ρ in a..b, (Fang P Q p ρ β - Fang P Q p ρ α) := by
  set K := Icc a b ×ˢ Icc α β with hKdef
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have cR := cont_dRad P Q p U hU hP hQ K hK
  have cA := cont_dAng P Q p U hU hP hQ K hK
  have dP : ∀ q ∈ K, DifferentiableAt ℝ P (Gp p q.1 q.2) := fun q hq =>
    (hP.differentiableOn (by norm_num) _ (hK q hq)).differentiableAt (hU.mem_nhds (hK q hq))
  have dQ : ∀ q ∈ K, DifferentiableAt ℝ Q (Gp p q.1 q.2) := fun q hq =>
    (hQ.differentiableOn (by norm_num) _ (hK q hq)).differentiableAt (hU.mem_nhds (hK q hq))
  have hsplit : ∀ q : ℝ × ℝ,
      q.1 • (fderiv ℝ P (Gp p q.1 q.2) (pt 1 0) + fderiv ℝ Q (Gp p q.1 q.2) (pt 0 1)) =
        dRad P Q p q.1 q.2 + dAng P Q p q.1 q.2 := fun q => (dRad_add_dAng P Q p q.1 q.2).symm
  simp_rw [hsplit]
  rw [integral_add (cR.integrableOn_compact hKc) (cA.integrableOn_compact hKc)]
  congr 1
  · -- radial part: θ outer
    rw [hKdef, Measure.volume_eq_prod, ← setIntegral_prod_swap (Icc a b) (Icc α β)]
    have hint : IntegrableOn (fun z : ℝ × ℝ => dRad P Q p z.swap.1 z.swap.2)
        (Icc α β ×ˢ Icc a b) := by
      refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
      refine cR.comp continuous_swap.continuousOn ?_
      intro z hz; exact ⟨hz.2, hz.1⟩
    rw [setIntegral_prod _ hint, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [uIcc_of_le hαβ] at hθ
    simp only [Prod.swap_prod_mk]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun ρ => ρ • Frad P Q p ρ θ)
      (fun ρ hρ => ?_) ?_
    · rw [uIcc_of_le hab] at hρ
      exact hasDerivAt_rad P Q p ρ θ (dP (ρ, θ) ⟨hρ, hθ⟩) (dQ (ρ, θ) ⟨hρ, hθ⟩)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      have hm : MapsTo (fun ρ : ℝ => (ρ, θ)) (Icc a b) K := fun ρ hρ => ⟨hρ, hθ⟩
      have := cR.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const)) hm
      exact this
  · -- angular part: ρ outer
    have hint : IntegrableOn (fun z : ℝ × ℝ => dAng P Q p z.1 z.2) K := cA.integrableOn_compact hKc
    rw [hKdef, Measure.volume_eq_prod] at *
    rw [setIntegral_prod _ hint, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun ρ hρ => ?_
    rw [uIcc_of_le hab] at hρ
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => Fang P Q p ρ θ)
      (fun θ hθ => ?_) ?_
    · rw [uIcc_of_le hαβ] at hθ
      exact hasDerivAt_ang P Q p ρ θ (dP (ρ, θ) ⟨hρ, hθ⟩) (dQ (ρ, θ) ⟨hρ, hθ⟩)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hαβ]
      have hm : MapsTo (fun θ : ℝ => (ρ, θ)) (Icc α β) K := fun θ hθ => ⟨hρ, hθ⟩
      have := cA.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) hm
      exact this

lemma integral_R2_polar (f : R2 → ℂ) (p : R2) :
    ∫ y, f y = ∫ q in polarCoord.target, q.1 • f (Gp p q.1 q.2) := by
  set E : R2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving E volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hEs : ∀ z : ℝ × ℝ, E.symm z = pt z.1 z.2 := by
    intro z; ext i; fin_cases i <;> rfl
  rw [← integral_add_left_eq_self (μ := volume) f p]
  rw [← hE.symm.integral_comp' (fun y => f (p + y)), ← integral_comp_polarCoord_symm]
  refine setIntegral_congr_fun (by exact polarCoord.open_target.measurableSet) fun q _ => ?_
  simp only [hEs, polarCoord, OpenPartialHomeomorph.mk_coe_symm, PartialEquiv.coe_symm_mk, Gp, eθ]
  congr 2
  ext i; fin_cases i <;> simp [pt]

lemma norm_Gp_sub (p : R2) (ρ θ : ℝ) (hρ : 0 ≤ ρ) : ‖Gp p ρ θ - p‖ = ρ := by
  have h1 : ‖eθ θ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [eθ, pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  rw [Gp, add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]

lemma Gp_periodic (p : R2) (ρ θ : ℝ) : Gp p ρ (θ + 2 * Real.pi) = Gp p ρ θ := by
  simp [Gp, eθ, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma Frad_periodic (P Q : R2 → ℂ) (p : R2) (ρ : ℝ) :
    Function.Periodic (fun θ => Frad P Q p ρ θ) (2 * Real.pi) := by
  intro θ; simp [Frad, Gp_periodic, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- area integral over an annular sector region given by a set `A` whose polar image is a box -/
lemma area_polar (f : R2 → ℂ) (p : R2) (A : Set R2) (hA : MeasurableSet A) (a b α β : ℝ)
    (ha : 0 ≤ a) (hα : -Real.pi ≤ α) (hβ : β ≤ Real.pi)
    (hAq : ∀ q ∈ polarCoord.target, Gp p q.1 q.2 ∈ A ↔ q ∈ Ioo a b ×ˢ Ioo α β) :
    ∫ y in A, f y = ∫ q in Ioo a b ×ˢ Ioo α β, q.1 • f (Gp p q.1 q.2) := by
  rw [← integral_indicator hA, integral_R2_polar _ p]
  have hsub : Ioo a b ×ˢ Ioo α β ⊆ polarCoord.target := by
    rw [polarCoord_target]
    intro q hq
    exact ⟨lt_of_le_of_lt ha hq.1.1, ⟨lt_of_le_of_lt hα hq.2.1, lt_of_lt_of_le hq.2.2 hβ⟩⟩
  have hm : MeasurableSet (Ioo a b ×ˢ Ioo α β) := measurableSet_Ioo.prod measurableSet_Ioo
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (f := fun q : ℝ × ℝ => q.1 • A.indicator f (Gp p q.1 q.2))
    (polarCoord.open_target.measurableSet) hsub]
  · refine setIntegral_congr_fun hm fun q hq => ?_
    simp only [indicator_of_mem ((hAq q (hsub hq)).2 hq)]
  · intro q hq
    have : Gp p q.1 q.2 ∉ A := fun h => hq.2 ((hAq q hq.1).1 h)
    simp [indicator_of_notMem this]

lemma Frad_eq (P Q : R2 → ℂ) (p : R2) (ρ θ : ℝ) :
    ρ • Frad P Q p ρ θ =
      (Real.cos θ • P (p + pt (ρ * Real.cos θ) (ρ * Real.sin θ)) +
        Real.sin θ • Q (p + pt (ρ * Real.cos θ) (ρ * Real.sin θ))) * ρ := by
  rw [Frad, Gp_eq, Complex.real_smul, mul_comm]

theorem dann (x : R2) (a b : ℝ) (ha : 0 < a) (hab : a < b) (U : Set R2)
    (hU : IsOpen U) (hsub : {y : R2 | a ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • P (x + pt (b * Real.cos ψ) (b * Real.sin ψ)) +
          Real.sin ψ • Q (x + pt (b * Real.cos ψ) (b * Real.sin ψ))) * b) -
      (∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (Real.cos ψ • P (x + pt (a * Real.cos ψ) (a * Real.sin ψ)) +
          Real.sin ψ • Q (x + pt (a * Real.cos ψ) (a * Real.sin ψ))) * a) =
      ∫ y in {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b},
        (fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1)) := by
  have hpi := Real.pi_pos
  have hAm : MeasurableSet {y : R2 | a < ‖y - x‖ ∧ ‖y - x‖ < b} :=
    show MeasurableSet ({y : R2 | a < ‖y - x‖} ∩ {y : R2 | ‖y - x‖ < b}) from
    ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)).measurableSet
  rw [area_polar _ x _ hAm a b (-Real.pi) Real.pi ha.le le_rfl le_rfl]
  swap
  · intro q hq
    rw [polarCoord_target] at hq
    simp only [mem_setOf_eq, norm_Gp_sub x q.1 q.2 hq.1.le, mem_prod, mem_Ioo]
    constructor
    · intro h; exact ⟨h, hq.2⟩
    · intro h; exact h.1
  have hK : ∀ q ∈ Icc a b ×ˢ Icc (-Real.pi) Real.pi, Gp x q.1 q.2 ∈ U := by
    intro q hq
    apply hsub
    simp only [mem_setOf_eq, norm_Gp_sub x q.1 q.2 (ha.le.trans hq.1.1)]
    exact hq.1
  have hae : (Ioo a b ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume]
      (Icc a b ×ˢ Icc (-Real.pi) Real.pi : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [setIntegral_congr_set hae, polar_box P Q x U hU hP hQ a b (-Real.pi) Real.pi hab.le
    (by linarith) hK]
  have hang : ∫ ρ in a..b, (Fang P Q x ρ Real.pi - Fang P Q x ρ (-Real.pi)) = 0 := by
    have : ∀ ρ, Fang P Q x ρ Real.pi = Fang P Q x ρ (-Real.pi) := by
      intro ρ
      have h1 : Gp x ρ Real.pi = Gp x ρ (-Real.pi) := by
        have := Gp_periodic x ρ (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
        exact this
      simp [Fang, h1]
    simp [this]
  rw [hang, add_zero]
  have hper : Function.Periodic (fun θ => b • Frad P Q x b θ - a • Frad P Q x a θ) (2 * Real.pi) := by
    intro θ; simp only [Frad_periodic P Q x b θ, Frad_periodic P Q x a θ]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at h1
  rw [h1]
  have cF : ∀ ρ ∈ Icc a b, ContinuousOn (fun θ => ρ • Frad P Q x ρ θ) univ := by
    intro ρ hρ
    have hK1 : ∀ q ∈ ({ρ} ×ˢ univ : Set (ℝ × ℝ)), Gp x q.1 q.2 ∈ U := by
      intro q hq
      have hq1 : q.1 = ρ := hq.1
      apply hsub
      simp only [mem_setOf_eq, hq1, norm_Gp_sub x ρ q.2 (by linarith [hρ.1])]
      exact hρ
    have hc := cont_Frad P Q x U hU hP hQ _ hK1
    have hm : MapsTo (fun θ : ℝ => (ρ, θ)) univ ({ρ} ×ˢ univ) := fun θ _ => ⟨rfl, trivial⟩
    have := hc.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id)) hm
    exact (continuousOn_const (c := ρ)).smul this
  have iF : ∀ ρ ∈ Icc a b, IntervalIntegrable (fun θ => ρ • Frad P Q x ρ θ) volume 0 (2 * Real.pi) :=
    fun ρ hρ => ((cF ρ hρ).mono (subset_univ _)).intervalIntegrable
  rw [intervalIntegral.integral_sub (iF b ⟨hab.le, le_rfl⟩) (iF a ⟨le_rfl, hab.le⟩)]
  simp only [Frad_eq]

theorem dhd (h R : ℝ) (hR : 0 < R) (U : Set R2) (hU : IsOpen U)
    (hsub : {y : R2 | ‖y - pt 0 h‖ ≤ R ∧ y 1 ≤ h} ⊆ U)
    (P Q : R2 → ℂ) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∫ t in (-R)..R, Q (pt t h)) +
      (∫ φ in (-Real.pi)..0,
        (Real.cos φ • P (pt (R * Real.cos φ) (h + R * Real.sin φ)) +
          Real.sin φ • Q (pt (R * Real.cos φ) (h + R * Real.sin φ))) * R) =
      ∫ y in {y : R2 | ‖y - pt 0 h‖ < R ∧ y 1 < h},
        (fderiv ℝ P y (pt 1 0) + fderiv ℝ Q y (pt 0 1)) := by
  have hpi := Real.pi_pos
  set c : R2 := pt 0 h with hc
  have hG1 : ∀ ρ θ, (Gp c ρ θ) 1 = h + ρ * Real.sin θ := by
    intro ρ θ; simp [Gp, eθ, c, pt]
  have hSm : MeasurableSet {y : R2 | ‖y - c‖ < R ∧ y 1 < h} :=
    show MeasurableSet ({y : R2 | ‖y - c‖ < R} ∩ {y : R2 | y 1 < h}) from
    ((isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous continuous_const)).measurableSet
  rw [area_polar _ c _ hSm 0 R (-Real.pi) 0 le_rfl le_rfl hpi.le]
  swap
  · intro q hq
    rw [polarCoord_target] at hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    simp only [mem_setOf_eq, norm_Gp_sub c q.1 q.2 (le_of_lt hq1), hG1, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      have hs : Real.sin q.2 < 0 := by
        by_contra hcon; push_neg at hcon; nlinarith [mul_nonneg (le_of_lt hq1) hcon]
      have : q.2 < 0 := by
        by_contra hcon; push_neg at hcon
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi hcon hq3.le]
      exact ⟨⟨hq1, h1⟩, hq2, this⟩
    · rintro ⟨⟨_, h1⟩, _, h2⟩
      exact ⟨h1, by nlinarith [Real.sin_neg_of_neg_of_neg_pi_lt h2 hq2]⟩
  have hK : ∀ q ∈ Icc 0 R ×ˢ Icc (-Real.pi) 0, Gp c q.1 q.2 ∈ U := by
    intro q hq
    apply hsub
    refine ⟨by rw [norm_Gp_sub c q.1 q.2 hq.1.1]; exact hq.1.2, ?_⟩
    rw [hG1]
    nlinarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hq.2.2 hq.2.1, hq.1.1]
  have hae : (Ioo 0 R ×ˢ Ioo (-Real.pi) 0 : Set (ℝ × ℝ)) =ᵐ[volume]
      (Icc 0 R ×ˢ Icc (-Real.pi) 0 : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  rw [setIntegral_congr_set hae, polar_box P Q c U hU hP hQ 0 R (-Real.pi) 0 hR.le
    (by linarith) hK]
  -- arc term
  have harc : ∫ θ in (-Real.pi)..0, (R • Frad P Q c R θ - (0 : ℝ) • Frad P Q c 0 θ) =
      ∫ φ in (-Real.pi)..0,
        (Real.cos φ • P (pt (R * Real.cos φ) (h + R * Real.sin φ)) +
          Real.sin φ • Q (pt (R * Real.cos φ) (h + R * Real.sin φ))) * R := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [zero_smul, sub_zero, Frad_eq]
    have : c + pt (R * Real.cos φ) (R * Real.sin φ) = pt (R * Real.cos φ) (h + R * Real.sin φ) := by
      ext i; fin_cases i <;> simp [c, pt]
    rw [this]
  -- line term
  have hl0 : ∀ ρ, Fang P Q c ρ 0 = Q (pt ρ h) := by
    intro ρ
    have : Gp c ρ 0 = pt ρ h := by ext i; fin_cases i <;> simp [Gp, eθ, c, pt]
    simp [Fang, this]
  have hlpi : ∀ ρ, Fang P Q c ρ (-Real.pi) = -Q (pt (-ρ) h) := by
    intro ρ
    have : Gp c ρ (-Real.pi) = pt (-ρ) h := by ext i; fin_cases i <;> simp [Gp, eθ, c, pt]
    simp [Fang, this]
  have hQc : ContinuousOn (fun t => Q (pt t h)) (Icc (-R) R) := by
    have hpt : Continuous (fun t : ℝ => pt t h) := by
      have : (fun t : ℝ => pt t h) = fun t => t • pt 1 0 + h • pt 0 1 := by
        funext t; exact pt_lin t h
      rw [this]; fun_prop
    refine hQ.continuousOn.comp hpt.continuousOn fun t ht => hsub ?_
    refine ⟨?_, by simp [pt]⟩
    have : pt t h - pt 0 h = t • pt 1 0 := by ext i; fin_cases i <;> simp [pt]
    rw [this, norm_smul]
    have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]
    rw [h1, mul_one, Real.norm_eq_abs, abs_le]; exact ⟨ht.1, ht.2⟩
  have hint1 : IntervalIntegrable (fun t => Q (pt t h)) volume (-R) R := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le (by linarith)]
  have hint2 : IntervalIntegrable (fun t => Q (pt t h)) volume 0 R :=
    hint1.mono_set (by rw [uIcc_of_le hR.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) le_rfl)
  have hint3 : IntervalIntegrable (fun t => Q (pt t h)) volume (-R) 0 :=
    hint1.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hR.le)
  have hint4 : IntervalIntegrable (fun t => Q (pt (-t) h)) volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    have hm : MapsTo (fun t : ℝ => -t) (Icc 0 R) (Icc (-R) R) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact hQc.comp continuous_neg.continuousOn hm
  have hline : ∫ ρ in (0 : ℝ)..R, (Fang P Q c ρ 0 - Fang P Q c ρ (-Real.pi)) =
      ∫ t in (-R)..R, Q (pt t h) := by
    simp only [hl0, hlpi, sub_neg_eq_add]
    rw [intervalIntegral.integral_add hint2 hint4, ← intervalIntegral.integral_add_adjacent_intervals hint3 hint2]
    rw [intervalIntegral.integral_comp_neg (fun t => Q (pt t h)), neg_zero]
    ring
  rw [harc, hline]
  ring


noncomputable def Lam (w : R2) : ℝ := ‖w‖ ^ 2 * Real.log (‖w‖ ^ 2)

noncomputable def Lam' (w : R2) : R2 →L[ℝ] ℝ :=
  (Real.log (‖w‖ ^ 2) + 1) • (2 • innerSL ℝ w)

lemma Lam_eq (w : R2) : Lam w = ‖w‖ * (2 * (‖w‖ * Real.log ‖w‖)) := by
  rw [Lam, Real.log_pow]; push_cast; ring

lemma norm_Lam' (w : R2) : ‖Lam' w‖ = 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖| := by
  rw [Lam', two_nsmul, ← two_smul ℝ, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two, Real.log_pow]
  rw [show |(↑(2:ℕ) * Real.log ‖w‖ + 1)| * (2 * ‖w‖) = 2 * (|(↑(2:ℕ) * Real.log ‖w‖ + 1)| * ‖w‖)
    by ring, ← abs_of_nonneg (norm_nonneg w), ← abs_mul, abs_of_nonneg (norm_nonneg w)]
  push_cast; ring_nf

lemma tendsto_mul_log_norm :
    Tendsto (fun w : R2 => ‖w‖ * Real.log ‖w‖) (𝓝 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.comp continuous_norm).tendsto (0 : R2)
  simpa [Function.comp_def] using h

lemma Lam_hasFDerivAt (w : R2) : HasFDerivAt Lam (Lam' w) w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, sub_zero]
    have hL0 : Lam 0 = 0 := by simp [Lam]
    rw [hL0]
    simp only [sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have := tendsto_mul_log_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c / 2))
    filter_upwards [this] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    simp only [ContinuousLinearMap.zero_apply, sub_zero]
    rw [Lam_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg h), abs_mul, abs_two]
    nlinarith [norm_nonneg h]
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    have := (Real.hasDerivAt_mul_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    exact this

lemma Lam'_continuous : Continuous Lam' := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun w => (norm_Lam' w).le) ?_
    have : Tendsto (fun w : R2 => 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖|) (𝓝 0) (𝓝 (2 * |2 * 0 + ‖(0:R2)‖|)) :=
      ((tendsto_mul_log_norm.const_mul 2).add (continuous_norm.tendsto 0)).abs.const_mul 2
    simpa using this
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    unfold Lam'
    refine ContinuousAt.smul (f := fun w : R2 => Real.log (‖w‖ ^ 2) + 1) ?_ ((innerSL ℝ (E := R2)).continuous.const_smul (2:ℕ)).continuousAt
    exact ((Real.continuousAt_log hN).comp (f := fun w : R2 => ‖w‖ ^ 2) (by fun_prop)).add continuousAt_const

lemma Lam_contDiff : ContDiff ℝ 1 Lam :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨Lam', Lam'_continuous, Lam_hasFDerivAt⟩


lemma two_innerSL_norm (w : R2) : ‖2 • innerSL ℝ w‖ = 2 * ‖w‖ := by
  rw [two_nsmul, ← two_smul ℝ, norm_smul, Real.norm_two, innerSL_apply_norm]

lemma Lam'_hasFDerivAt (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt Lam' D w ∧
      ‖D‖ ≤ 2 * |Real.log (‖w‖ ^ 2) + 1| + 4 := by
  have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := (Real.hasDerivAt_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hc : HasFDerivAt (fun z : R2 => Real.log (‖z‖ ^ 2) + 1)
      ((‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ w)) w := h1.add_const 1
  have hT : HasFDerivAt (fun z : R2 => 2 • innerSL ℝ z) (2 • innerSL ℝ (E := R2)) w :=
    (innerSL ℝ (E := R2)).hasFDerivAt.const_smul 2
  have hD := hc.smul hT
  refine ⟨_, hD, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, ContinuousLinearMap.coe_smul', Pi.smul_apply]
  have h1 := abs_real_inner_le_norm u v
  have h2 := abs_real_inner_le_norm w u
  have h3 := abs_real_inner_le_norm w v
  have hNpos : 0 < ‖w‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  calc _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * |inner ℝ u v|) +
        (‖w‖ ^ 2)⁻¹ * (2 * |inner ℝ w u|) * (2 * |inner ℝ w v|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos), abs_two]
        have e : ((innerSL ℝ) u) v = inner ℝ u v := rfl
        rw [e, abs_mul (2:ℝ) (inner ℝ w v), abs_two]
    _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * (‖u‖ * ‖v‖)) +
        (‖w‖ ^ 2)⁻¹ * (2 * (‖w‖ * ‖u‖)) * (2 * (‖w‖ * ‖v‖)) := by gcongr
    _ = (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖ := by
        field_simp
        ring

/-- second derivative of `Q * Lam` away from the origin -/
lemma QLam_second (Q : R2 → ℝ) (hQ : ContDiff ℝ 2 Q) (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ (fun z => Q z * Lam z)) D w ∧
      ‖D‖ ≤ |Q w| * (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) +
        2 * ‖fderiv ℝ Q w‖ * ‖Lam' w‖ + |Lam w| * ‖fderiv ℝ (fderiv ℝ Q) w‖ := by
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hQ1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  have hQ1d : Differentiable ℝ (fderiv ℝ Q) := hQ1.differentiable (by norm_num)
  have hfd : fderiv ℝ (fun z => Q z * Lam z) = fun z => Q z • Lam' z + Lam z • fderiv ℝ Q z := by
    funext z
    exact ((hQd z).hasFDerivAt.mul (Lam_hasFDerivAt z)).fderiv
  obtain ⟨DL, hDL, hDLb⟩ := Lam'_hasFDerivAt w hw
  rw [hfd]
  have hD := ((hQd w).hasFDerivAt.smul hDL).add ((Lam_hasFDerivAt w).smul (hQ1d w).hasFDerivAt)
  refine ⟨_, hD, ?_⟩
  have hb := hDLb
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have a1 := DL.le_opNorm₂ u v
  have a2 := (fderiv ℝ Q w).le_opNorm u
  have a3 := (Lam' w).le_opNorm v
  have a4 := (fderiv ℝ (fderiv ℝ Q) w).le_opNorm₂ u v
  have a5 := (Lam' w).le_opNorm u
  have a6 := (fderiv ℝ Q w).le_opNorm v
  rw [Real.norm_eq_abs] at *
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hQ0 := abs_nonneg (Q w)
  have hL0 := abs_nonneg (Lam w)
  have hn1 := norm_nonneg (fderiv ℝ Q w)
  have hn2 := norm_nonneg (Lam' w)
  have hn3 := norm_nonneg (fderiv ℝ (fderiv ℝ Q) w)
  have hn4 := norm_nonneg DL
  calc _ ≤ |Q w| * |DL u v| + |fderiv ℝ Q w u| * |Lam' w v| +
        (|Lam w| * |fderiv ℝ (fderiv ℝ Q) w u v| + |Lam' w u| * |fderiv ℝ Q w v|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
          ((abs_add_le _ _).trans ?_)) <;> rw [abs_mul, abs_mul]
    _ ≤ |Q w| * ((2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖) +
        (‖fderiv ℝ Q w‖ * ‖u‖) * (‖Lam' w‖ * ‖v‖) +
        (|Lam w| * (‖fderiv ℝ (fderiv ℝ Q) w‖ * ‖u‖ * ‖v‖) +
          (‖Lam' w‖ * ‖u‖) * (‖fderiv ℝ Q w‖ * ‖v‖)) := by
        gcongr
        exact a1.trans (by gcongr)
    _ = _ := by ring


lemma integrableOn_norm_sub_inv (y : R2) :
    IntegrableOn (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) (ball y 1) := by
  have hg : IntegrableOn (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
      (by simp [finrank_euclideanSpace]) (by simp [finrank_euclideanSpace])
      (Eventually.of_forall fun w => ?_) ?_
    · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have h1 := ((integrable_indicator_iff measurableSet_ball).mpr hg).comp_sub_right y
  rw [← integrable_indicator_iff measurableSet_ball]
  have e : (ball y 1).indicator (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) =
      fun t => (ball 0 1).indicator (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (t - y) := by
    funext x
    simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero]
  rw [e]; exact h1

lemma memLp_log_bound (y : R2) (f : R2 → ℂ) (K : ℝ) (p : ENNReal) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict (ball y 1)))
    (hb : ∀ x ∈ ball y 1, x ≠ y → ‖f x‖ ≤ K * (1 + |Real.log ‖x - y‖|)) :
    MemLp f p (volume.restrict (ball y 1)) := by
  set P := p.toReal with hPdef
  have hP : 1 ≤ P := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hP0 : 0 < P := by linarith
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp1; simp at hp1
  rw [← integrable_norm_rpow_iff hf hp0 hp]
  set M := (|K| * (1 + P)) ^ P
  refine Integrable.mono' ((integrableOn_norm_sub_inv y).const_mul M)
    (hf.norm.aemeasurable.pow_const P).aestronglyMeasurable ?_
  have hne : ∀ᵐ x ∂(volume.restrict (ball y 1)), x ≠ y := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton y
  filter_upwards [hne, ae_restrict_mem measurableSet_ball] with x hxy hx
  set r := ‖x - y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr1 : r < 1 := by rw [mem_ball, dist_eq_norm] at hx; exact hx
  have hl := Real.abs_log_mul_self_rpow_lt r (1 / P) hr0 hr1.le (by positivity)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _), one_div_one_div] at hl
  have hinv : r ^ (1 / P) * r ^ (-1 / P) = 1 := by
    rw [← Real.rpow_add hr0]; ring_nf; exact Real.rpow_zero r
  have hpos' : 0 < r ^ (-1 / P) := Real.rpow_pos_of_pos hr0 _
  have hlog : |Real.log r| ≤ P * r ^ (-1 / P) := by
    have := mul_lt_mul_of_pos_right hl hpos'
    rw [mul_assoc, hinv, mul_one] at this
    exact this.le
  have hone : 1 ≤ r ^ (-1 / P) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hfx : ‖f x‖ ≤ |K| * (1 + P) * r ^ (-1 / P) := by
    calc ‖f x‖ ≤ K * (1 + |Real.log r|) := hb x hx hxy
      _ ≤ |K| * (1 + |Real.log r|) := by
          gcongr
          exact le_abs_self K
      _ ≤ |K| * (r ^ (-1 / P) + P * r ^ (-1 / P)) := by gcongr
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖f x‖ ^ P ≤ (|K| * (1 + P) * r ^ (-1 / P)) ^ P :=
        Real.rpow_le_rpow (norm_nonneg _) hfx hP0.le
    _ = M * r ^ (-1 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hpos'.le, ← Real.rpow_mul hr0.le]
        congr 2
        field_simp


lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff
lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)

lemma summable_cJ (x : ℝ) : Summable fun m => cJ m * x ^ m := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_one_div, mul_comm (|x| ^ m)]
  exact mul_le_mul_of_nonneg_right (abs_cJ_le m) (by positivity)

noncomputable def dJ (A B : ℝ) (m : ℕ) : ℝ := cJ (m + 1) * (A ^ (m + 1) - B ^ (m + 1))

noncomputable def qJ (A B : ℝ) (t : ℝ) : ℝ := ∑' m, dJ A B m * t ^ m

lemma contDiff_qJ (A B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (qJ A B) := by
  refine contDiff_powerSeries (dJ A B) (fun r hr => ?_)
  have hs := ((Real.summable_pow_div_factorial (|A| * r)).mul_left |A|).add
    ((Real.summable_pow_div_factorial (|B| * r)).mul_left |B|)
  refine hs.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 : |cJ (m + 1)| ≤ 1 / (m.factorial : ℝ) := by
    refine (abs_cJ_le (m + 1)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hf (by exact_mod_cast Nat.factorial_le (by omega))
  have h2 : |A ^ (m + 1) - B ^ (m + 1)| ≤ |A| * |A| ^ m + |B| * |B| ^ m := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, pow_succ', pow_succ']
  calc |dJ A B m| * r ^ m ≤ (1 / (m.factorial : ℝ)) * (|A| * |A| ^ m + |B| * |B| ^ m) * r ^ m := by
        rw [dJ, abs_mul]; gcongr
    _ = _ := by rw [mul_pow, mul_pow]; field_simp

lemma PJ_sub (A B t : ℝ) : PJ (A * t) - PJ (B * t) = t * qJ A B t := by
  unfold PJ qJ
  rw [← (summable_cJ (A * t)).tsum_sub (summable_cJ (B * t))]
  have hs : Summable fun m => cJ m * (A * t) ^ m - cJ m * (B * t) ^ m :=
    (summable_cJ (A * t)).sub (summable_cJ (B * t))
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, sub_self, zero_add]
  congr 1; funext m
  rw [dJ]; ring

noncomputable def bG (k : ℝ) (w : R2) : ℂ := if k = 0 then 0 else bF k w

lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring

lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]

lemma phi_diff_eq (k k1 : ℝ) (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (x y : R2) (hx : x ≠ y) :
    Phi k1 x y - Phi k x y =
      ((-(1 / (4 * Real.pi)) * (qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) * Lam (x - y)) : ℝ) : ℂ) +
        (bG k1 (x - y) - bG k (x - y)) := by
  rw [phi_decomp' k1 hk1 x y hx, phi_decomp' k hk x y hx, aF_eq, aF_eq, phi0_eq]
  have key := PJ_sub (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2)
  have keyC : (PJ (k1 ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) - (PJ (k ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) =
      ((‖x - y‖ ^ 2 * qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) : ℝ) : ℂ) := by
    rw [← key]; push_cast; ring
  unfold Lam
  push_cast
  push_cast at keyC
  linear_combination (-(1 / (4 * (Real.pi : ℂ))) * (Real.log (‖x - y‖ ^ 2) : ℂ)) * keyC


noncomputable def Pser (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, c m * s ^ m

def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun m => |c m| * r ^ m

def Dco (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def Sh (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c m

lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [_root_.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [_root_.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

/-- Bessel ODE for `P_J`: `(s P_J')' = -P_J`. -/
lemma coeff_J (m : ℕ) : Dco (Sh (Dco cJ)) m = -cJ m := by
  simp only [Dco, Sh, cJ]
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [hfs, pow_succ]
  field_simp

/-- the `Y₀` series part: `(s Q')' + Q = -P_J'` with `Q = Sh cS` -/
lemma coeff_S (m : ℕ) : Dco (Sh (Dco (Sh cS))) m = -(Sh cS m) - Dco cJ m := by
  cases m with
  | zero =>
    simp [Dco, Sh, cS, cJ, harmonic]
  | succ n =>
    simp only [Dco, Sh, cS, cJ]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have hH : (harmonic (n + 1 + 1) : ℝ) = harmonic (n + 1) + 1 / ((n : ℝ) + 2) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH, hf1]
    push_cast
    field_simp
    ring


/-- `Δ (G ∘ |· - z|²) = 4 (t G'(t))'` at `t = |x - z|²`. -/
lemma lap_radial (G G1 : ℝ → ℝ) (z x : R2) (d : ℝ)
    (hG : ∀ᶠ t in 𝓝 (‖x - z‖ ^ 2), HasDerivAt G (G1 t) t)
    (hG1 : DifferentiableAt ℝ G1 (‖x - z‖ ^ 2))
    (hd : HasDerivAt (fun t => t * G1 t) d (‖x - z‖ ^ 2)) :
    Laplacian.laplacian (fun y : R2 => G (‖y - z‖ ^ 2)) x = 4 * d := by
  set N : R2 → ℝ := fun y => ‖y - z‖ ^ 2 with hNdef
  have hN : ∀ y, HasFDerivAt N (2 • innerSL ℝ (y - z)) y := fun y =>
    (((hasFDerivAt_id y).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  set g2 := deriv G1 (N x)
  have hg2 : HasDerivAt G1 g2 (N x) := hG1.hasDerivAt
  have hd' : d = G1 (N x) + N x * g2 := by
    have := (hasDerivAt_id (N x)).mul hg2
    simp only [id, one_mul] at this
    exact hd.unique this
  set T : R2 → (R2 →L[ℝ] ℝ) := fun y => G1 (N y) • (2 • innerSL ℝ (y - z)) with hT
  have hev : ∀ᶠ y in 𝓝 x, HasDerivAt G (G1 (N y)) (N y) :=
    ((hN x).continuousAt.eventually hG)
  have hfd : fderiv ℝ (fun y => G (N y)) =ᶠ[𝓝 x] T := by
    filter_upwards [hev] with y hy
    exact (hy.comp_hasFDerivAt y (hN y)).fderiv
  have hc : HasFDerivAt (fun y => G1 (N y)) (g2 • (2 • innerSL ℝ (x - z))) x :=
    hg2.comp_hasFDerivAt x (hN x)
  have hlin := (((innerSL ℝ (E := R2)).hasFDerivAt (x := x - z)).comp x
    ((hasFDerivAt_id x).sub_const z)).const_smul 2
  have hTd := hc.smul hlin
  have hTd' : HasFDerivAt T (G1 (N x) • (2 • (innerSL ℝ (E := R2)).comp (ContinuousLinearMap.id ℝ R2)) +
      (g2 • (2 • innerSL ℝ (x - z))).smulRight (2 • innerSL ℝ (x - z))) x := hTd
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply]
  rw [show (fun y : R2 => G (‖y - z‖ ^ 2)) = fun y => G (N y) from rfl, hfd.fderiv_eq, hTd'.fderiv]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply]
  have hNx : N x = (x - z) 0 ^ 2 + (x - z) 1 ^ 2 := by
    simp only [hNdef, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] 
  rw [hd', hNx]
  simp only [PiLp.sub_apply]
  ring


noncomputable def PJ1 : ℝ → ℝ := Pser (Dco cJ)
noncomputable def Qs : ℝ → ℝ := Pser (Sh cS)
noncomputable def Q1 : ℝ → ℝ := Pser (Dco (Sh cS))

lemma Pser_neg (c : ℕ → ℝ) (s : ℝ) : Pser (fun m => -c m) s = -Pser c s := by
  unfold Pser; rw [← tsum_neg]; congr 1; funext m; ring

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_PJ1 (s : ℝ) : HasDerivAt PJ1 (Pser (Dco (Dco cJ)) s) s :=
  hasDerivAt_Pser entire_cJ.dco s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s
lemma hasDerivAt_Q1 (s : ℝ) : HasDerivAt Q1 (Pser (Dco (Dco (Sh cS))) s) s :=
  hasDerivAt_Pser entire_cS.sh.dco s

lemma thetaJ (s : ℝ) : HasDerivAt (fun s => s * PJ1 s) (-PJ s) s := by
  have e : (fun s => s * PJ1 s) = Pser (Sh (Dco cJ)) := funext fun s => mul_Pser entire_cJ.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cJ.dco.sh s
  have e2 : Pser (Dco (Sh (Dco cJ))) s = -PJ s := by
    rw [show Dco (Sh (Dco cJ)) = fun m => -cJ m from funext coeff_J, Pser_neg]; rfl
  rwa [e2] at h

lemma thetaQ (s : ℝ) : HasDerivAt (fun s => s * Q1 s) (-Qs s - PJ1 s) s := by
  have e : (fun s => s * Q1 s) = Pser (Sh (Dco (Sh cS))) :=
    funext fun s => mul_Pser entire_cS.sh.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cS.sh.dco.sh s
  have e2 : Pser (Dco (Sh (Dco (Sh cS)))) s = -Qs s - PJ1 s := by
    rw [show Dco (Sh (Dco (Sh cS))) = fun m => -(Sh cS m) - Dco cJ m from funext coeff_S]
    unfold Pser Qs PJ1 Pser
    rw [← tsum_neg, ← (entire_cS.sh.summable s).neg.tsum_sub (entire_cJ.dco.summable s)]
    congr 1; funext m; ring
  rwa [e2] at h

lemma Qs_eq (s : ℝ) : s * PS s = Qs s := mul_Pser entire_cS s

lemma diff_PJ1 : Differentiable ℝ PJ1 := fun s => (hasDerivAt_PJ1 s).differentiableAt
lemma diff_Q1 : Differentiable ℝ Q1 := fun s => (hasDerivAt_Q1 s).differentiableAt

/-- the real radial profiles -/
noncomputable def ell (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log t
noncomputable def ell1 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * t⁻¹
noncomputable def Jt (A t : ℝ) : ℝ := PJ (A * t)
noncomputable def J1t (A t : ℝ) : ℝ := A * PJ1 (A * t)
noncomputable def Rt (A t : ℝ) : ℝ := Jt A t * ell t + -(1 / (2 * Real.pi)) * Qs (A * t)
noncomputable def R1t (A t : ℝ) : ℝ :=
  J1t A t * ell t + Jt A t * ell1 t + -(1 / (2 * Real.pi)) * (A * Q1 (A * t))

lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

lemma ode_Jt (A t : ℝ) : HasDerivAt (fun t => t * J1t A t) (-A * Jt A t) t := by
  have h := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have e : (fun t => t * J1t A t) = (fun s => s * PJ1 s) ∘ fun t => A * id t := by
    funext t; simp [J1t]; ring
  rw [e]; exact h.congr_deriv (by simp only [Jt]; ring)

lemma ode_Rt (A t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * R1t A t) (-A * Rt A t) t := by
  set F : ℝ → ℝ := fun t => ((A * t) * PJ1 (A * t)) * ell t + Jt A t * (-(1 / (4 * Real.pi))) +
    -(1 / (2 * Real.pi)) * ((A * t) * Q1 (A * t))
  have hev : F =ᶠ[𝓝 t] fun t => t * R1t A t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp only [F, R1t, J1t, ell1]
    field_simp
  have hθJ := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hθQ := (thetaQ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hF : HasDerivAt F ((-PJ (A * t) * (A * 1)) * ell t + ((A * t) * PJ1 (A * t)) * ell1 t +
      J1t A t * (-(1 / (4 * Real.pi))) +
      -(1 / (2 * Real.pi)) * ((-Qs (A * t) - PJ1 (A * t)) * (A * 1))) t := by
    have := ((hθJ.mul (hasDerivAt_ell t ht.ne')).add
      ((hasDerivAt_Jt A t).mul_const (-(1 / (4 * Real.pi))))).add
      (hθQ.const_mul (-(1 / (2 * Real.pi))))
    simp only [Function.comp_def, id] at this
    exact this
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Rt, Jt, J1t, ell, ell1]
  field_simp
  ring

lemma ode_ell (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * ell1 t) 0 t := by
  refine (hasDerivAt_const t (-(1 / (4 * Real.pi)))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [ell1]; field_simp

lemma contDiff_Qs {n : WithTop ℕ∞} : ContDiff ℝ n Qs := by
  have : Qs = fun s => s * PS s := funext fun s => (Qs_eq s).symm
  rw [this]; exact contDiff_id.mul contDiff_PS


/-- `J(s) = J₀(k s)` as a function of the radius -/
noncomputable def Jr (k s : ℝ) : ℝ := Jt (k ^ 2 / 4) (s ^ 2)

lemma hasDerivAt_Jr (k s : ℝ) : HasDerivAt (Jr k) (2 * s * J1t (k ^ 2 / 4) (s ^ 2)) s := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have := (hasDerivAt_Jt (k ^ 2 / 4) (s ^ 2)).comp s h1
  exact this.congr_deriv (by ring)

lemma continuous_Jr (k : ℝ) : Continuous (Jr k) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_Jr k s).continuousAt

/-- the Bessel identity in integrated form: `s J'(s) = -k² ∫₀ˢ r J(r) dr` -/
lemma Jr_ode (k s : ℝ) :
    s * (2 * s * J1t (k ^ 2 / 4) (s ^ 2)) = -(k ^ 2) * ∫ r in (0 : ℝ)..s, r * Jr k r := by
  set A := k ^ 2 / 4
  set F : ℝ → ℝ := fun s => 2 * (s ^ 2 * J1t A (s ^ 2)) + k ^ 2 * ∫ r in (0 : ℝ)..s, r * Jr k r
  have hc : Continuous fun r => r * Jr k r := continuous_id.mul (continuous_Jr k)
  have hF : ∀ s, HasDerivAt F 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have h2 := (ode_Jt A (s ^ 2)).comp s h1
    have h3 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have := (h2.const_mul 2).add (h3.const_mul (k ^ 2))
    refine this.congr_deriv ?_
    simp only [Jr, A]; ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) s 0
  simp only [F] at hconst
  simp at hconst
  linarith

lemma Jr_zero (k : ℝ) : Jr k 0 = 1 := by
  simp only [Jr, Jt, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

lemma norm_Gp_sub' (p : R2) (s θ : ℝ) : ‖Gp p s θ - p‖ = |s| := by
  have h1 : ‖eθ θ‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [eθ, pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
  rw [Gp, add_sub_cancel_left, norm_smul, h1, mul_one, Real.norm_eq_abs]

lemma lap_eq2 (f : R2 → ℂ) (y : R2) :
    Laplacian.laplacian f y =
      fderiv ℝ (fderiv ℝ f) y (pt 1 0) (pt 1 0) + fderiv ℝ (fderiv ℝ f) y (pt 0 1) (pt 0 1) := by
  have e1 : (pt 1 0 : R2) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp [pt]
  have e2 : (pt 0 1 : R2) = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp [pt]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply, e1, e2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

section circle
variable (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ) (hu : ContDiffOn ℝ 2 u U)
  (x : R2) (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.closedBall x ρ ⊆ U)

/-- the integral of `u` over the circle of radius `s` -/
noncomputable def mfun (s : ℝ) : ℂ := ∫ θ in (-Real.pi)..Real.pi, u (Gp x s θ)

include hU hu hρ hball

lemma Gp_mem (s θ : ℝ) (hs : |s| ≤ ρ) : Gp x s θ ∈ U :=
  hball (by rw [Metric.mem_closedBall, dist_eq_norm, norm_Gp_sub']; exact hs)

lemma mfun_hasDerivAt (s : ℝ) (hs : |s| < ρ) :
    HasDerivAt (mfun u x) (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ u (Gp x s θ) (eθ θ)) s := by
  have hdu := hu.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hK : IsCompact (Metric.closedBall x ρ) := isCompact_closedBall x ρ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hdu.mono hball)
  have hG : ∀ s', Continuous fun θ => Gp x s' θ := fun s' => by
    unfold Gp; exact continuous_const.add (continuous_eθ.const_smul s')
  have hS : Ioo (-ρ) ρ ∈ 𝓝 s := Ioo_mem_nhds (by linarith [neg_abs_le s]) (by linarith [le_abs_self s])
  have hmemS : ∀ s' ∈ Ioo (-ρ) ρ, ∀ θ, Gp x s' θ ∈ U := fun s' hs' θ =>
    Gp_mem U hU u hu x ρ hρ hball s' θ (abs_le.mpr ⟨hs'.1.le, hs'.2.le⟩)
  have hcont : ∀ s' ∈ Ioo (-ρ) ρ, Continuous fun θ => u (Gp x s' θ) := fun s' hs' =>
    hu.continuousOn.comp_continuous (hG s') (hmemS s' hs')
  have hcont' : Continuous fun θ => fderiv ℝ u (Gp x s θ) (eθ θ) :=
    (hdu.comp_continuous (hG s) (hmemS s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩)).clm_apply
      continuous_eθ
  have hsS : s ∈ Ioo (-ρ) ρ := ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => B)
    (F' := fun s' θ => fderiv ℝ u (Gp x s' θ) (eθ θ)) hS ?_ ?_ hcont'.aestronglyMeasurable ?_ ?_ ?_).2
  · filter_upwards [hS] with s' hs' using (hcont s' hs').aestronglyMeasurable
  · exact (hcont s hsS).intervalIntegrable _ _
  · refine Eventually.of_forall fun θ _ s' hs' => ?_
    have hmem : Gp x s' θ ∈ Metric.closedBall x ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_Gp_sub']
      exact abs_le.mpr ⟨hs'.1.le, hs'.2.le⟩
    have h1 : ‖eθ θ‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [eθ, pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    calc ‖fderiv ℝ u (Gp x s' θ) (eθ θ)‖ ≤ ‖fderiv ℝ u (Gp x s' θ)‖ * ‖eθ θ‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B := by rw [h1, mul_one]; exact hB _ hmem
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun θ _ s' hs' => ?_
    have hd : DifferentiableAt ℝ u (Gp x s' θ) :=
      (hu.differentiableOn (by norm_num) _ (hmemS s' hs' θ)).differentiableAt
        (hU.mem_nhds (hmemS s' hs' θ))
    have hL : HasDerivAt (fun s : ℝ => Gp x s θ) (eθ θ) s' := by
      have := ((hasDerivAt_id s').smul_const (eθ θ)).const_add x
      simpa [Gp] using this
    exact hd.hasFDerivAt.comp_hasDerivAt s' hL
end circle

lemma div_grad_eq_lap (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ) (hu : ContDiffOn ℝ 2 u U) (y : R2)
    (hy : y ∈ U) :
    fderiv ℝ (fun y => fderiv ℝ u y (pt 1 0)) y (pt 1 0) +
      fderiv ℝ (fun y => fderiv ℝ u y (pt 0 1)) y (pt 0 1) = Laplacian.laplacian u y := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) y :=
    ((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn (by norm_num) y hy).differentiableAt
      (hU.mem_nhds hy)
  rw [lap_eq2, fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp

set_option maxHeartbeats 1000000 in
lemma flux_identity (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ) (hu : ContDiffOn ℝ 2 u U)
    (x : R2) (ρ : ℝ) (hρ : 0 < ρ) (hball : Metric.closedBall x ρ ⊆ U)
    (hH : ∀ y ∈ U, Laplacian.laplacian u y + (k : ℂ) ^ 2 * u y = 0) (s : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ ρ) :
    (s : ℂ) * ∫ θ in (-Real.pi)..Real.pi, fderiv ℝ u (Gp x s θ) (eθ θ) =
      -(k : ℂ) ^ 2 * ∫ r in (0 : ℝ)..s, (r : ℂ) * mfun u x r := by
  have hpi := Real.pi_pos
  set P : R2 → ℂ := fun y => fderiv ℝ u y (pt 1 0)
  set Q : R2 → ℂ := fun y => fderiv ℝ u y (pt 0 1)
  have hP : ContDiffOn ℝ 1 P U :=
    (hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hQ : ContDiffOn ℝ 1 Q U :=
    (hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hK : ∀ q ∈ Icc 0 s ×ˢ Icc (-Real.pi) Real.pi, Gp x q.1 q.2 ∈ U := fun q hq =>
    Gp_mem U hU u hu x ρ hρ hball q.1 q.2 (by rw [abs_of_nonneg hq.1.1]; exact hq.1.2.trans hs)
  have hpb := polar_box P Q x U hU hP hQ 0 s (-Real.pi) Real.pi hs0 (by linarith) hK
  -- right side
  have hang : ∫ r in (0 : ℝ)..s, (Fang P Q x r Real.pi - Fang P Q x r (-Real.pi)) = 0 := by
    have : ∀ r, Fang P Q x r Real.pi = Fang P Q x r (-Real.pi) := by
      intro r
      have h1 : Gp x r Real.pi = Gp x r (-Real.pi) := by
        have := Gp_periodic x r (-Real.pi)
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
        exact this
      simp [Fang, h1]
    simp [this]
  have hrad : ∀ θ, (s • Frad P Q x s θ - (0 : ℝ) • Frad P Q x 0 θ) =
      (s : ℂ) * fderiv ℝ u (Gp x s θ) (eθ θ) := by
    intro θ
    rw [zero_smul, sub_zero, Frad, clm_eθ, Complex.real_smul]
  rw [hang, add_zero] at hpb
  simp_rw [hrad] at hpb
  rw [intervalIntegral.integral_const_mul] at hpb
  rw [← hpb]
  -- left side: Fubini
  have hcongr : ∀ q ∈ Icc 0 s ×ˢ Icc (-Real.pi) Real.pi,
      q.1 • (fderiv ℝ P (Gp x q.1 q.2) (pt 1 0) + fderiv ℝ Q (Gp x q.1 q.2) (pt 0 1)) =
        (-(k : ℂ) ^ 2) * ((q.1 : ℂ) * u (Gp x q.1 q.2)) := by
    intro q hq
    rw [div_grad_eq_lap U hU u hu _ (hK q hq)]
    have := hH _ (hK q hq)
    rw [Complex.real_smul, show Laplacian.laplacian u (Gp x q.1 q.2) = -(k : ℂ) ^ 2 * u (Gp x q.1 q.2) by
      linear_combination this]
    ring
  have hmeas : MeasurableSet (Icc (0 : ℝ) s ×ˢ Icc (-Real.pi) Real.pi) :=
    measurableSet_Icc.prod measurableSet_Icc
  rw [setIntegral_congr_fun hmeas hcongr, integral_const_mul]
  congr 1
  have hG : Continuous fun q : ℝ × ℝ => Gp x q.1 q.2 := continuous_Gp x
  have hcont : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) * u (Gp x q.1 q.2))
      (Icc 0 s ×ˢ Icc (-Real.pi) Real.pi) :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hu.continuousOn.comp hG.continuousOn hK)
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs0]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only
  rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rfl

lemma integral_eθ : ∫ θ in (-Real.pi)..Real.pi, eθ θ = 0 := by
  have e : eθ = fun θ => Real.cos θ • (pt 1 0 : R2) + Real.sin θ • (pt 0 1 : R2) := by
    funext θ; rw [eθ, pt_lin (Real.cos θ) (Real.sin θ)]
  rw [e, intervalIntegral.integral_add, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, integral_cos, integral_sin]
  · simp
  · exact (Real.continuous_cos.smul continuous_const).intervalIntegrable _ _
  · exact (Real.continuous_sin.smul continuous_const).intervalIntegrable _ _

set_option maxHeartbeats 1000000 in
/-- the mean value property of the Helmholtz equation on small circles -/
theorem circle_mean (k : ℝ) (U : Set R2) (hU : IsOpen U) (u : R2 → ℂ) (hu : ContDiffOn ℝ 2 u U)
    (x : R2) (ρ : ℝ) (hρ : 0 < ρ) (hkρ : k ^ 2 * ρ ^ 2 ≤ 1) (hball : Metric.closedBall x ρ ⊆ U)
    (hH : ∀ y ∈ U, Laplacian.laplacian u y + (k : ℂ) ^ 2 * u y = 0) (s : ℝ) (hs0 : 0 ≤ s)
    (hs : s ≤ ρ / 2) :
    mfun u x s = 2 * Real.pi * u x * (Jr k s : ℂ) := by
  set ρ' := ρ / 2 with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  set D : ℝ → ℂ := fun s => mfun u x s - 2 * Real.pi * u x * (Jr k s : ℂ) with hDdef
  set D' : ℝ → ℂ := fun s => (∫ θ in (-Real.pi)..Real.pi, fderiv ℝ u (Gp x s θ) (eθ θ)) -
    2 * Real.pi * u x * ((2 * s * J1t (k ^ 2 / 4) (s ^ 2) : ℝ) : ℂ) with hD'def
  have hDd : ∀ s, |s| < ρ → HasDerivAt D (D' s) s := fun s hs =>
    (mfun_hasDerivAt U hU u hu x ρ hρ hball s hs).sub
      (((hasDerivAt_Jr k s).ofReal_comp).const_mul (2 * Real.pi * u x))
  have hDc : ContinuousOn D (Icc 0 ρ') := fun s hs =>
    (hDd s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])).continuousAt.continuousWithinAt
  have hD0 : D 0 = 0 := by
    simp only [hDdef, mfun, Jr_zero]
    have : ∀ θ, Gp x 0 θ = x := fun θ => by simp [Gp]
    simp only [this, intervalIntegral.integral_const]
    push_cast; simp; ring
  -- the integral equation for `D`
  have hrm : ∀ s, 0 ≤ s → s ≤ ρ' → IntervalIntegrable (fun r : ℝ => (r : ℂ) * D r) volume 0 s := by
    intro s hs0 hs
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs0]
    exact (Complex.continuous_ofReal.continuousOn).mul (hDc.mono (Icc_subset_Icc le_rfl hs))
  have hident : ∀ s, 0 ≤ s → s ≤ ρ' → (s : ℂ) * D' s = -(k : ℂ) ^ 2 * ∫ r in (0 : ℝ)..s, (r : ℂ) * D r := by
    intro s hs0 hs
    have h1 := flux_identity k U hU u hu x ρ hρ hball hH s hs0 (by linarith)
    have h2 := Jr_ode k s
    have hmJ : IntervalIntegrable (fun r : ℝ => (r : ℂ) * mfun u x r) volume 0 s := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs0]
      refine (Complex.continuous_ofReal.continuousOn).mul fun r hr => ?_
      exact (mfun_hasDerivAt U hU u hu x ρ hρ hball r (by rw [abs_of_nonneg hr.1]; linarith [hr.2])).continuousAt.continuousWithinAt
    have hJJ : IntervalIntegrable (fun r : ℝ => (r : ℂ) * (2 * Real.pi * u x * (Jr k r : ℂ))) volume 0 s :=
      ((Complex.continuous_ofReal.mul (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_Jr k))))).intervalIntegrable _ _
    have e : (fun r : ℝ => (r : ℂ) * D r) =
        fun r : ℝ => (r : ℂ) * mfun u x r - (r : ℂ) * (2 * Real.pi * u x * (Jr k r : ℂ)) := by
      funext r; simp only [hDdef]; ring
    rw [e, intervalIntegral.integral_sub hmJ hJJ]
    have e2 : (fun r : ℝ => (r : ℂ) * (2 * Real.pi * u x * (Jr k r : ℂ))) =
        fun r => (2 * Real.pi * u x) * (((r * Jr k r : ℝ)) : ℂ) := by
      funext r; push_cast; ring
    rw [e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    simp only [hD'def]
    rw [mul_sub, h1]
    have h2c : ((s * (2 * s * J1t (k ^ 2 / 4) (s ^ 2)) : ℝ) : ℂ) =
        ((-(k ^ 2) * ∫ r in (0 : ℝ)..s, r * Jr k r : ℝ) : ℂ) := by rw [h2]
    push_cast at h2c ⊢
    linear_combination (-(2 * Real.pi * u x)) * h2c
  -- maximum of `‖D‖` on `[0, ρ']`
  obtain ⟨s1, hs1, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ρ')).exists_isMaxOn
    ⟨0, le_rfl, hρ'0.le⟩ hDc.norm
  set K := ‖D s1‖ with hK
  have hKb : ∀ s ∈ Icc 0 ρ', ‖D s‖ ≤ K := fun s hs => hmax hs
  have hK0 : 0 ≤ K := norm_nonneg _
  -- derivative bound
  have hD'b : ∀ s ∈ Icc 0 ρ', ‖D' s‖ ≤ k ^ 2 * ρ' * K / 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · subst h0
      have : D' 0 = 0 := by
        simp only [hD'def]
        have hG : ∀ θ, Gp x 0 θ = x := fun θ => by simp [Gp]
        simp only [hG]
        rw [ContinuousLinearMap.intervalIntegral_comp_comm (fderiv ℝ u x)
          (continuous_eθ.intervalIntegrable _ _), integral_eθ]
        simp
      rw [this, norm_zero]; positivity
    · have h := hident s hs.1 hs.2
      have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have hD's : D' s = -(k : ℂ) ^ 2 * (∫ r in (0 : ℝ)..s, (r : ℂ) * D r) / s := by
        field_simp; linear_combination h
      have hint : ‖∫ r in (0 : ℝ)..s, (r : ℂ) * D r‖ ≤ K * (s ^ 2 / 2) := by
        have := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun r : ℝ => (r : ℂ) * D r)
          (g := fun r => K * r) hs.1 (Eventually.of_forall fun r hr => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1, mul_comm]
            exact mul_le_mul_of_nonneg_right (hKb r ⟨hr.1.le, hr.2.trans hs.2⟩) hr.1.le)
          ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume) _ _)
        refine this.trans (le_of_eq ?_)
        rw [intervalIntegral.integral_const_mul, integral_id]; ring
      rw [hD's, norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, sq_abs]
      rw [div_le_iff₀ hpos]
      calc k ^ 2 * ‖∫ r in (0 : ℝ)..s, (r : ℂ) * D r‖ ≤ k ^ 2 * (K * (s ^ 2 / 2)) := by gcongr
        _ ≤ k ^ 2 * ρ' * K / 2 * s := by
            have : s ≤ ρ' := hs.2
            have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
            nlinarith [mul_nonneg hk2 hK0, mul_nonneg (mul_nonneg hk2 hK0) hpos.le]
  -- mean value inequality
  have hmvt : ∀ s ∈ Icc 0 ρ', ‖D s - D 0‖ ≤ k ^ 2 * ρ' * K / 2 * ‖s - 0‖ := fun s hs =>
    (convex_Icc 0 ρ').norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hDd t (by rw [abs_of_nonneg ht.1]; linarith [ht.2])).hasDerivWithinAt)
      hD'b ⟨le_rfl, hρ'0.le⟩ hs
  have hKle : K ≤ K / 8 := by
    have := hmvt s1 hs1
    rw [hD0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg hs1.1] at this
    have hs1' : s1 ≤ ρ' := hs1.2
    have hk : k ^ 2 * ρ' ^ 2 ≤ 1 / 4 := by rw [hρ']; nlinarith
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    calc K ≤ k ^ 2 * ρ' * K / 2 * s1 := this
      _ ≤ k ^ 2 * ρ' * K / 2 * ρ' := by gcongr
      _ = (k ^ 2 * ρ' ^ 2) * K / 2 := by ring
      _ ≤ (1 / 4) * K / 2 := by gcongr
      _ = K / 8 := by ring
  have hK00 : K = 0 := by linarith
  have := hKb s ⟨hs0, hs⟩
  rw [hK00] at this
  have hDs : D s = 0 := norm_le_zero_iff.mp this
  simp only [hDdef] at hDs
  linear_combination hDs


lemma intInt_abs_rpow {β : ℝ} (hβ : β < 1) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => |s| ^ (-β)) volume a b := by
  have hr : -1 < -β := by linarith
  suffices h : ∀ c : ℝ, IntervalIntegrable (fun s : ℝ => |s| ^ (-β)) volume 0 c from
    (h a).symm.trans (h b)
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun s : ℝ => |s| ^ (-β)) volume 0 c := by
    intro c hc
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hr
    rw [intervalIntegrable_iff, uIoc_of_le hc] at h1 ⊢
    refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioc
    simp only [abs_of_pos hs.1]
  intro c
  rcases le_total 0 c with hc | hc
  · exact hpos c hc
  · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
    simpa [abs_neg] using hpos (-c) (by linarith)

/-- the majorant, infinite on the singular line -/
noncomputable def wmaj (C β c0 : ℝ) (t : ℝ) : ENNReal :=
  if t = c0 then ⊤ else ENNReal.ofReal (|C| * |t - c0| ^ (-β))

lemma lintegral_wmaj_shift {β : ℝ} (hβ : β < 1) (C c0 a δ ρ' : ℝ) (ha : |a - c0| ≤ δ)
    (hρ' : 0 ≤ ρ') (hρδ : ρ' ≤ δ) :
    ∫⁻ t in Icc (-ρ') ρ', wmaj C β c0 (a + t) ≤
      ENNReal.ofReal (∫ s in (-(2 * δ))..(2 * δ), |C| * |s| ^ (-β)) := by
  have hint := intInt_abs_rpow hβ (-(2 * δ)) (2 * δ)
  -- the singular point is null
  have hae : (fun t => wmaj C β c0 (a + t)) =ᵐ[volume.restrict (Icc (-ρ') ρ')]
      fun t => ENNReal.ofReal (|C| * |a - c0 + t| ^ (-β)) := by
    have hnull : volume ({c0 - a} : Set ℝ) = 0 := measure_singleton _
    refine ae_restrict_of_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
    have : a + t ≠ c0 := fun h => ht (by simp; linarith)
    simp only [wmaj, this, if_false]
    congr 3; ring
  rw [setLIntegral_congr_fun_ae measurableSet_Icc (Eventually.of_forall fun _ _ => rfl) |>.trans
    (lintegral_congr_ae hae)]
  -- shift to an integral over `[a-c0-ρ', a-c0+ρ']`
  have hg : IntervalIntegrable (fun s : ℝ => |C| * |s| ^ (-β)) volume (a - c0 - ρ') (a - c0 + ρ') :=
    (intInt_abs_rpow hβ _ _).const_mul _
  have hgi : IntegrableOn (fun t : ℝ => |C| * |a - c0 + t| ^ (-β)) (Icc (-ρ') ρ') := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have := hg.comp_add_left (a - c0)
    rwa [show a - c0 - ρ' - (a - c0) = -ρ' by ring, show a - c0 + ρ' - (a - c0) = ρ' by ring] at this
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun t => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left (fun s => |C| * |s| ^ (-β)) (a - c0)]
  -- monotonicity in the interval
  have hle1 : -(2 * δ) ≤ a - c0 + -ρ' := by rw [abs_le] at ha; linarith
  have hle2 : a - c0 + ρ' ≤ 2 * δ := by rw [abs_le] at ha; linarith
  have hnn : ∀ s, 0 ≤ |C| * |s| ^ (-β) := fun s => by positivity
  apply intervalIntegral.integral_mono_interval hle1 (by linarith) hle2
  · exact Eventually.of_forall fun s => hnn s
  · exact (intInt_abs_rpow hβ _ _).const_mul _

lemma polar_lintegral_bound (x : R2) (ρ' : ℝ) (hρ' : 0 < ρ') (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ q in Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi, ENNReal.ofReal q.1 * g ((Gp x q.1 q.2) 1) ≤
      ENNReal.ofReal (2 * ρ') * ∫⁻ t in Icc (-ρ') ρ', g (x 1 + t) := by
  have hpi := Real.pi_pos
  have hsym : ∀ q : ℝ × ℝ, polarCoord.symm q = (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := fun q => rfl
  have hG1 : ∀ q : ℝ × ℝ, (Gp x q.1 q.2) 1 = x 1 + q.1 * Real.sin q.2 := fun q => by
    simp [Gp, eθ, pt]
  set R : Set (ℝ × ℝ) := Icc (-ρ') ρ' ×ˢ Icc (-ρ') ρ' with hR
  set F : ℝ × ℝ → ENNReal := R.indicator (fun p => g (x 1 + p.2)) with hF
  have hRm : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  -- replace the closed box by the open one
  have hae : (Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi : Set (ℝ × ℝ)) =ᵐ[volume]
      (Ioo 0 ρ' ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
  rw [setLIntegral_congr hae]
  have hsub : (Ioo 0 ρ' ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)) ⊆ polarCoord.target := by
    rw [polarCoord_target]
    intro q hq; exact ⟨hq.1.1, hq.2⟩
  have heq : ∀ q ∈ (Ioo 0 ρ' ×ˢ Ioo (-Real.pi) Real.pi : Set (ℝ × ℝ)),
      ENNReal.ofReal q.1 * g ((Gp x q.1 q.2) 1) = ENNReal.ofReal q.1 • F (polarCoord.symm q) := by
    intro q hq
    have hmem : polarCoord.symm q ∈ R := by
      rw [hsym]
      have h1 := abs_le.mp (show |q.1 * Real.cos q.2| ≤ ρ' by
        rw [abs_mul, abs_of_pos hq.1.1]
        nlinarith [Real.abs_cos_le_one q.2, abs_nonneg (Real.cos q.2), hq.1.2])
      have h2 := abs_le.mp (show |q.1 * Real.sin q.2| ≤ ρ' by
        rw [abs_mul, abs_of_pos hq.1.1]
        nlinarith [Real.abs_sin_le_one q.2, abs_nonneg (Real.sin q.2), hq.1.2])
      exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩
    rw [smul_eq_mul, hF, indicator_of_mem hmem, hsym, hG1]
  rw [setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) heq]
  calc ∫⁻ q in Ioo 0 ρ' ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal q.1 • F (polarCoord.symm q)
      ≤ ∫⁻ q in polarCoord.target, ENNReal.ofReal q.1 • F (polarCoord.symm q) := lintegral_mono_set hsub
    _ = ∫⁻ p, F p := lintegral_comp_polarCoord_symm F
    _ = ∫⁻ p in R, g (x 1 + p.2) := lintegral_indicator hRm _
    _ = ENNReal.ofReal (2 * ρ') * ∫⁻ t in Icc (-ρ') ρ', g (x 1 + t) := by
        rw [Measure.volume_eq_prod, setLIntegral_prod]
        · simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
            Real.volume_Icc]
          rw [mul_comm]; congr 2; ring
        · exact ((hg.comp (measurable_const.add measurable_snd))).aemeasurable

lemma abs_coord_R2 (y : R2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

set_option maxHeartbeats 2000000 in
/-- `helmholtz_line_bounded` for `β < 1`, by the mean value property -/
theorem hlb_small (k : ℝ) (hk : 0 < k) (c0 δ : ℝ) (hδ : 0 < δ) (u : R2 → ℂ)
    (hu : ContDiffOn ℝ 2 u {x | |x 1 - c0| < 2 * δ})
    (hH : IsHelmholtzOn {x | |x 1 - c0| < 2 * δ} k u) (β C : ℝ) (hβ : β < 1)
    (hb : ∀ x : R2, |x 1 - c0| < 2 * δ → x 1 ≠ c0 → ‖u x‖ ≤ C * |x 1 - c0| ^ (-β)) :
    ∃ C' : ℝ, ∀ x : R2, |x 1 - c0| ≤ δ → ‖u x‖ ≤ C' := by
  have hpi := Real.pi_pos
  set U : Set R2 := {x | |x 1 - c0| < 2 * δ} with hUdef
  have hc1 : Continuous (fun x : R2 => x 1) := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp (hc1.sub continuous_const)) continuous_const
  -- `J ≥ 1/2` near `0`
  obtain ⟨δ', hδ', hJ⟩ := Metric.continuousAt_iff.mp (continuous_Jr k).continuousAt (1 / 2) (by norm_num)
  rw [Jr_zero] at hJ
  have hJ12 : ∀ r, |r| < δ' → 1 / 2 ≤ Jr k r := fun r hr => by
    have := hJ (show dist r 0 < δ' by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq, abs_lt] at this; linarith [this.1]
  set ρ' := min (δ / 4) (min (1 / (2 * (k + 1))) (δ' / 2)) with hρ'
  have hρ'0 : 0 < ρ' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ'1 : ρ' ≤ δ / 4 := min_le_left _ _
  have hρ'2 : ρ' ≤ 1 / (2 * (k + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'3 : ρ' ≤ δ' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := 2 * ρ' with hρ
  have hkρ : k ^ 2 * ρ ^ 2 ≤ 1 := by
    have h1 : k * ρ ≤ 1 := by
      rw [hρ]
      have : 2 * ρ' * (k + 1) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hρ'2 (by positivity : (0 : ℝ) ≤ 2 * (k + 1))
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
      nlinarith
    have h0 : 0 ≤ k * ρ := by positivity
    nlinarith
  -- the weighted integral of `J`
  set IJ := ∫ r in (0 : ℝ)..ρ', r * Jr k r with hIJ
  have hIJ0 : ρ' ^ 2 / 4 ≤ IJ := by
    have h1 : ∫ r in (0 : ℝ)..ρ', r / 2 = ρ' ^ 2 / 4 := by
      rw [intervalIntegral.integral_div, integral_id]; ring
    rw [← h1]
    apply intervalIntegral.integral_mono_on hρ'0.le
    · exact (continuous_id.div_const 2).intervalIntegrable _ _
    · exact (continuous_id.mul (continuous_Jr k)).intervalIntegrable _ _
    · intro r hr
      have := hJ12 r (by rw [abs_of_nonneg hr.1]; linarith [hr.2])
      nlinarith [hr.1]
  set Λ := 2 * ρ' * ∫ s in (-(2 * δ))..(2 * δ), |C| * |s| ^ (-β) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ ∫ s in (-(2 * δ))..(2 * δ), |C| * |s| ^ (-β) :=
      intervalIntegral.integral_nonneg (by linarith) fun s _ => by positivity
    positivity
  refine ⟨Λ / (2 * Real.pi * (ρ' ^ 2 / 4)), fun x hx => ?_⟩
  have hball : Metric.closedBall x ρ ⊆ U := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 := (abs_coord_R2 (y - x) 1).trans hy
    simp only [PiLp.sub_apply] at h1
    show |y 1 - c0| < 2 * δ
    calc |y 1 - c0| = |(y 1 - x 1) + (x 1 - c0)| := by ring_nf
      _ ≤ |y 1 - x 1| + |x 1 - c0| := abs_add_le _ _
      _ < 2 * δ := by rw [hρ] at h1; linarith
  have cm : ∀ r ∈ Icc 0 ρ', mfun u x r = 2 * Real.pi * u x * (Jr k r : ℂ) := fun r hr =>
    circle_mean k U hU u hu x ρ (by positivity) hkρ hball hH r hr.1 (by rw [hρ]; linarith [hr.2])
  -- (A1) the radial average
  have A1 : ∫ r in (0 : ℝ)..ρ', (r : ℂ) * mfun u x r = 2 * Real.pi * u x * (IJ : ℂ) := by
    rw [intervalIntegral.integral_congr (g := fun r : ℝ => (2 * Real.pi * u x) * ((r * Jr k r : ℝ) : ℂ))
      (fun r hr => by
        rw [uIcc_of_le hρ'0.le] at hr
        simp only; rw [cm r hr]; push_cast; ring),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  -- (A2) as an integral over the polar box
  have hK : ∀ q ∈ Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi, Gp x q.1 q.2 ∈ U := fun q hq =>
    Gp_mem U hU u hu x ρ (by positivity) hball q.1 q.2
      (by rw [abs_of_nonneg hq.1.1, hρ]; linarith [hq.1.2])
  have A2 : ∫ r in (0 : ℝ)..ρ', (r : ℂ) * mfun u x r =
      ∫ q in Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi, (q.1 : ℂ) * u (Gp x q.1 q.2) := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) * u (Gp x q.1 q.2))
        (Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hu.continuousOn.comp (continuous_Gp x).continuousOn hK)
    rw [Measure.volume_eq_prod, setIntegral_prod _
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hρ'0.le]
    refine intervalIntegral.integral_congr fun r _ => ?_
    simp only [mfun]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  -- (A3) the lintegral bound
  have hwm : Measurable (wmaj C β c0) := by
    unfold wmaj
    refine Measurable.ite (measurableSet_singleton c0) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((continuous_abs.comp (continuous_id.sub continuous_const)).measurable.pow_const _))
  have hpt : ∀ q ∈ Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi,
      ‖(q.1 : ℂ) * u (Gp x q.1 q.2)‖ₑ ≤ ENNReal.ofReal q.1 * wmaj C β c0 ((Gp x q.1 q.2) 1) := by
    intro q hq
    rw [enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1.1]
    gcongr
    unfold wmaj
    split_ifs with h
    · exact le_top
    · rw [← ofReal_norm_eq_enorm]
      apply ENNReal.ofReal_le_ofReal
      exact (hb _ (hK q hq) h).trans (by gcongr; exact le_abs_self C)
  have hmain : ENNReal.ofReal (‖u x‖ * (2 * Real.pi * IJ)) ≤ ENNReal.ofReal Λ := by
    have e1 : ENNReal.ofReal (‖u x‖ * (2 * Real.pi * IJ)) =
        ‖∫ q in Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi, (q.1 : ℂ) * u (Gp x q.1 q.2)‖ₑ := by
      rw [← A2, A1, ← ofReal_norm_eq_enorm]
      congr 1
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith [hIJ0, sq_nonneg ρ'] : (0 : ℝ) ≤ IJ)]
      rw [show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]]
      ring
    rw [e1]
    calc ‖∫ q in Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi, (q.1 : ℂ) * u (Gp x q.1 q.2)‖ₑ
        ≤ ∫⁻ q in Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi, ‖(q.1 : ℂ) * u (Gp x q.1 q.2)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ q in Icc 0 ρ' ×ˢ Icc (-Real.pi) Real.pi,
            ENNReal.ofReal q.1 * wmaj C β c0 ((Gp x q.1 q.2) 1) :=
          setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) hpt
      _ ≤ ENNReal.ofReal (2 * ρ') * ∫⁻ t in Icc (-ρ') ρ', wmaj C β c0 (x 1 + t) :=
          polar_lintegral_bound x ρ' hρ'0 _ hwm
      _ ≤ ENNReal.ofReal (2 * ρ') * ENNReal.ofReal (∫ s in (-(2 * δ))..(2 * δ), |C| * |s| ^ (-β)) := by
          gcongr
          exact lintegral_wmaj_shift hβ C c0 (x 1) δ ρ' (by linarith) hρ'0.le (by linarith)
      _ = ENNReal.ofReal Λ := by rw [← ENNReal.ofReal_mul (by positivity)]
  have h2 : ‖u x‖ * (2 * Real.pi * IJ) ≤ Λ := (ENNReal.ofReal_le_ofReal_iff hΛ0).mp hmain
  have hden : 0 < 2 * Real.pi * (ρ' ^ 2 / 4) := by positivity
  rw [le_div_iff₀ hden]
  calc ‖u x‖ * (2 * Real.pi * (ρ' ^ 2 / 4)) ≤ ‖u x‖ * (2 * Real.pi * IJ) := by gcongr
    _ ≤ Λ := h2


set_option maxHeartbeats 2000000 in
/-- area mean bound on small discs, uniform in the centre -/
lemma area_mean (k : ℝ) (hk : 0 < k) (c0 δ : ℝ) (hδ : 0 < δ) (u : R2 → ℂ)
    (hu : ContDiffOn ℝ 2 u {x | |x 1 - c0| < 2 * δ})
    (hH : IsHelmholtzOn {x | |x 1 - c0| < 2 * δ} k u) :
    ∃ ρ' > (0 : ℝ), ρ' ≤ δ / 8 ∧ ∀ r : ℝ, 0 < r → r ≤ ρ' → ∀ z : R2, |z 1 - c0| ≤ 3 * δ / 2 →
      ∀ g : ℝ → ENNReal, Measurable g → (∀ y ∈ Metric.closedBall z r, ‖u y‖ₑ ≤ g (y 1)) →
        ENNReal.ofReal (‖u z‖ * (2 * Real.pi * (r ^ 2 / 4))) ≤
          ENNReal.ofReal (2 * r) * ∫⁻ t in Icc (-r) r, g (z 1 + t) := by
  have hpi := Real.pi_pos
  set U : Set R2 := {x | |x 1 - c0| < 2 * δ} with hUdef
  have hc1 : Continuous (fun x : R2 => x 1) := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hU : IsOpen U := isOpen_lt (continuous_abs.comp (hc1.sub continuous_const)) continuous_const
  obtain ⟨δ', hδ', hJ⟩ := Metric.continuousAt_iff.mp (continuous_Jr k).continuousAt (1 / 2) (by norm_num)
  rw [Jr_zero] at hJ
  have hJ12 : ∀ r, |r| < δ' → 1 / 2 ≤ Jr k r := fun r hr => by
    have := hJ (show dist r 0 < δ' by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq, abs_lt] at this; linarith [this.1]
  set ρ' := min (δ / 8) (min (1 / (2 * (k + 1))) (δ' / 2)) with hρ'
  have hρ'0 : 0 < ρ' := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hρ'1 : ρ' ≤ δ / 8 := min_le_left _ _
  have hρ'2 : ρ' ≤ 1 / (2 * (k + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'3 : ρ' ≤ δ' / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ', hρ'0, hρ'1, fun r hr0 hr z hz g hg hbd => ?_⟩
  set ρ := 2 * r with hρ
  have hkρ : k ^ 2 * ρ ^ 2 ≤ 1 := by
    have h1 : k * ρ ≤ 1 := by
      rw [hρ]
      have : 2 * r * (k + 1) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right (hr.trans hρ'2) (by positivity : (0 : ℝ) ≤ 2 * (k + 1))
        rw [div_mul_cancel₀ _ (by positivity)] at this; linarith
      nlinarith
    have h0 : 0 ≤ k * ρ := by positivity
    nlinarith
  set IJ := ∫ s in (0 : ℝ)..r, s * Jr k s with hIJ
  have hIJ0 : r ^ 2 / 4 ≤ IJ := by
    have h1 : ∫ s in (0 : ℝ)..r, s / 2 = r ^ 2 / 4 := by
      rw [intervalIntegral.integral_div, integral_id]; ring
    rw [← h1]
    apply intervalIntegral.integral_mono_on hr0.le
    · exact (continuous_id.div_const 2).intervalIntegrable _ _
    · exact (continuous_id.mul (continuous_Jr k)).intervalIntegrable _ _
    · intro s hs
      have := hJ12 s (by rw [abs_of_nonneg hs.1]; linarith [hs.2])
      nlinarith [hs.1]
  have hball : Metric.closedBall z ρ ⊆ U := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 := (abs_coord_R2 (y - z) 1).trans hy
    simp only [PiLp.sub_apply] at h1
    show |y 1 - c0| < 2 * δ
    calc |y 1 - c0| = |(y 1 - z 1) + (z 1 - c0)| := by ring_nf
      _ ≤ |y 1 - z 1| + |z 1 - c0| := abs_add_le _ _
      _ < 2 * δ := by rw [hρ] at h1; linarith
  have cm : ∀ s ∈ Icc 0 r, mfun u z s = 2 * Real.pi * u z * (Jr k s : ℂ) := fun s hs =>
    circle_mean k U hU u hu z ρ (by positivity) hkρ hball hH s hs.1 (by rw [hρ]; linarith [hs.2])
  have A1 : ∫ s in (0 : ℝ)..r, (s : ℂ) * mfun u z s = 2 * Real.pi * u z * (IJ : ℂ) := by
    rw [intervalIntegral.integral_congr (g := fun s : ℝ => (2 * Real.pi * u z) * ((s * Jr k s : ℝ) : ℂ))
      (fun s hs => by
        rw [uIcc_of_le hr0.le] at hs
        simp only; rw [cm s hs]; push_cast; ring),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hK : ∀ q ∈ Icc 0 r ×ˢ Icc (-Real.pi) Real.pi, Gp z q.1 q.2 ∈ U := fun q hq =>
    Gp_mem U hU u hu z ρ (by positivity) hball q.1 q.2
      (by rw [abs_of_nonneg hq.1.1, hρ]; linarith [hq.1.2])
  have A2 : ∫ s in (0 : ℝ)..r, (s : ℂ) * mfun u z s =
      ∫ q in Icc 0 r ×ˢ Icc (-Real.pi) Real.pi, (q.1 : ℂ) * u (Gp z q.1 q.2) := by
    have hcont : ContinuousOn (fun q : ℝ × ℝ => (q.1 : ℂ) * u (Gp z q.1 q.2))
        (Icc 0 r ×ˢ Icc (-Real.pi) Real.pi) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hu.continuousOn.comp (continuous_Gp z).continuousOn hK)
    rw [Measure.volume_eq_prod, setIntegral_prod _
      (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr0.le]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [mfun]
    rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hpt : ∀ q ∈ Icc 0 r ×ˢ Icc (-Real.pi) Real.pi,
      ‖(q.1 : ℂ) * u (Gp z q.1 q.2)‖ₑ ≤ ENNReal.ofReal q.1 * g ((Gp z q.1 q.2) 1) := by
    intro q hq
    rw [enorm_mul, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1.1]
    gcongr
    exact hbd _ (by rw [Metric.mem_closedBall, dist_eq_norm, norm_Gp_sub', abs_of_nonneg hq.1.1]; exact hq.1.2)
  have e1 : ENNReal.ofReal (‖u z‖ * (2 * Real.pi * IJ)) =
      ‖∫ q in Icc 0 r ×ˢ Icc (-Real.pi) Real.pi, (q.1 : ℂ) * u (Gp z q.1 q.2)‖ₑ := by
    rw [← A2, A1, ← ofReal_norm_eq_enorm]
    congr 1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [hIJ0, sq_nonneg r] : (0 : ℝ) ≤ IJ)]
    rw [show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]]
    ring
  calc ENNReal.ofReal (‖u z‖ * (2 * Real.pi * (r ^ 2 / 4)))
      ≤ ENNReal.ofReal (‖u z‖ * (2 * Real.pi * IJ)) := by gcongr
    _ = ‖∫ q in Icc 0 r ×ˢ Icc (-Real.pi) Real.pi, (q.1 : ℂ) * u (Gp z q.1 q.2)‖ₑ := e1
    _ ≤ ∫⁻ q in Icc 0 r ×ˢ Icc (-Real.pi) Real.pi, ‖(q.1 : ℂ) * u (Gp z q.1 q.2)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ q in Icc 0 r ×ˢ Icc (-Real.pi) Real.pi, ENNReal.ofReal q.1 * g ((Gp z q.1 q.2) 1) :=
        setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) hpt
    _ ≤ ENNReal.ofReal (2 * r) * ∫⁻ t in Icc (-r) r, g (z 1 + t) :=
        polar_lintegral_bound z r hr0 _ hg

lemma step_bound (u : R2 → ℂ) (c0 r : ℝ) (hr0 : 0 < r) (z : R2)
    (hA : ∀ g : ℝ → ENNReal, Measurable g → (∀ y ∈ Metric.closedBall z r, ‖u y‖ₑ ≤ g (y 1)) →
        ENNReal.ofReal (‖u z‖ * (2 * Real.pi * (r ^ 2 / 4))) ≤
          ENNReal.ofReal (2 * r) * ∫⁻ t in Icc (-r) r, g (z 1 + t))
    (η T G : ℝ) (hη : 0 < η) (hT : 0 ≤ T) (hG : 0 ≤ G)
    (hb : ∀ y ∈ Metric.closedBall z r, ‖u y‖ ≤ if |y 1 - c0| ≤ η then T else G) :
    ‖u z‖ ≤ 8 * η / (Real.pi * r) * T + 8 / Real.pi * G := by
  have hpi := Real.pi_pos
  set g : ℝ → ENNReal := fun t => ENNReal.ofReal (if |t - c0| ≤ η then T else G)
  have hg : Measurable g := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ measurable_const measurable_const)
    exact measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  have h1 := hA g hg (fun y hy => by
    rw [← ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (hb y hy))
  have hpw : ∀ t, g (z 1 + t) ≤ (Icc (c0 - z 1 - η) (c0 - z 1 + η)).indicator
      (fun _ => ENNReal.ofReal T) t + ENNReal.ofReal G := fun t => by
    simp only [g]
    split_ifs with h
    · have : t ∈ Icc (c0 - z 1 - η) (c0 - z 1 + η) := by
        rw [abs_le] at h; constructor <;> linarith [h.1, h.2]
      rw [indicator_of_mem this]; exact le_self_add
    · exact le_add_self
  have h2 : ∫⁻ t in Icc (-r) r, g (z 1 + t) ≤ ENNReal.ofReal T * ENNReal.ofReal (2 * η) +
      ENNReal.ofReal G * ENNReal.ofReal (2 * r) := by
    calc ∫⁻ t in Icc (-r) r, g (z 1 + t)
        ≤ ∫⁻ t in Icc (-r) r, ((Icc (c0 - z 1 - η) (c0 - z 1 + η)).indicator
            (fun _ => ENNReal.ofReal T) t + ENNReal.ofReal G) := lintegral_mono hpw
      _ = ENNReal.ofReal T * (volume.restrict (Icc (-r) r)) (Icc (c0 - z 1 - η) (c0 - z 1 + η)) +
            ENNReal.ofReal G * volume (Icc (-r) r) := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_const measurableSet_Icc,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal T * volume (Icc (c0 - z 1 - η) (c0 - z 1 + η)) +
            ENNReal.ofReal G * volume (Icc (-r) r) := by
          gcongr
          exact Measure.restrict_le_self
      _ = _ := by rw [Real.volume_Icc, Real.volume_Icc]; congr 3 <;> ring
  have h3 : ENNReal.ofReal (‖u z‖ * (2 * Real.pi * (r ^ 2 / 4))) ≤
      ENNReal.ofReal (2 * r * (T * (2 * η) + G * (2 * r))) := by
    refine h1.trans ?_
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * r),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hT, ENNReal.ofReal_mul hG]
    gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
  have hden : 0 < 2 * Real.pi * (r ^ 2 / 4) := by positivity
  rw [← le_div_iff₀ hden] at h4
  refine h4.trans (le_of_eq ?_)
  field_simp
  ring


/-- the iterated bound `G j (n+1) = a j * G (j+1) n + b j`, `G j 0 = M` -/
noncomputable def Gs (a b : ℕ → ℝ) (M : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => M
  | j, n + 1 => a j * Gs a b M (j + 1) n + b j

lemma Gs_nonneg (a b : ℕ → ℝ) (M : ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hM : 0 ≤ M) :
    ∀ n j, 0 ≤ Gs a b M j n := by
  intro n; induction n with
  | zero => intro j; simpa [Gs] using hM
  | succ n ih => intro j; simp only [Gs]; exact add_nonneg (mul_nonneg (ha j) (ih _)) (hb j)

lemma Gs_eq (a b : ℕ → ℝ) (M : ℝ) : ∀ n j, Gs a b M j n =
    (∑ i ∈ Finset.range n, (∏ l ∈ Finset.range i, a (j + l)) * b (j + i)) +
      (∏ l ∈ Finset.range n, a (j + l)) * M := by
  intro n; induction n with
  | zero => intro j; simp [Gs]
  | succ n ih =>
    intro j
    simp only [Gs, ih (j + 1)]
    have hp : ∀ i, ∏ l ∈ Finset.range (i + 1), a (j + l) =
        (∏ l ∈ Finset.range i, a (j + 1 + l)) * a j := fun i => by
      rw [Finset.prod_range_succ']
      congr 1
      · exact Finset.prod_congr rfl fun l _ => by rw [show j + (l + 1) = j + 1 + l by omega]
    have hb : ∀ i, b (j + (i + 1)) = b (j + 1 + i) := fun i => by
      rw [show j + (i + 1) = j + 1 + i by omega]
    rw [Finset.sum_range_succ', hp n]
    simp only [hp, hb, Finset.prod_range_zero, one_mul, add_zero]
    rw [mul_add, Finset.mul_sum]
    have : ∀ i ∈ Finset.range n, a j * ((∏ l ∈ Finset.range i, a (j + 1 + l)) * b (j + 1 + i)) =
        (∏ l ∈ Finset.range i, a (j + 1 + l)) * a j * b (j + 1 + i) := fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    ring

set_option maxHeartbeats 1000000 in
theorem solution (k : ℝ) (hk : 0 < k) (c0 δ : ℝ) (hδ : 0 < δ) (u : R2 → ℂ)
    (hu : ContDiffOn ℝ 2 u {x | |x 1 - c0| < 2 * δ})
    (hH : IsHelmholtzOn {x | |x 1 - c0| < 2 * δ} k u) (β C : ℝ) (hβ : 1 ≤ β)
    (hb : ∀ x : R2, |x 1 - c0| < 2 * δ → x 1 ≠ c0 → ‖u x‖ ≤ C * |x 1 - c0| ^ (-β)) :
    ∃ C' : ℝ, ∀ x : R2, |x 1 - c0| ≤ δ → ‖u x‖ ≤ C' := by
  have hpi := Real.pi_pos
  obtain ⟨ρ', hρ'0, hρ'δ, hA⟩ := area_mean k hk c0 δ hδ u hu hH
  set q : ℝ := (4 : ℝ) ^ β
  have hq : 1 ≤ q := Real.one_le_rpow (by norm_num) (by linarith)
  set r : ℕ → ℝ := fun j => ρ' * (1 / 2) ^ j
  set η : ℕ → ℝ := fun j => ρ' * Real.pi / 16 * (1 / 4) ^ j
  set a : ℕ → ℝ := fun j => (1 / 2) ^ (j + 1)
  set b : ℕ → ℝ := fun j => 8 / Real.pi * (|C| * (η j) ^ (-β))
  have hr0 : ∀ j, 0 < r j := fun j => by positivity
  have hη0 : ∀ j, 0 < η j := fun j => by positivity
  have ha0 : ∀ j, 0 ≤ a j := fun j => by positivity
  have hb0 : ∀ j, 0 ≤ b j := fun j => by positivity
  set t : ℕ → ℝ := fun i => (∏ l ∈ Finset.range i, a l) * b i
  have ht0 : ∀ i, 0 ≤ t i := fun i => mul_nonneg (Finset.prod_nonneg fun l _ => ha0 l) (hb0 i)
  have hbq : ∀ j, b (j + 1) = b j * q := fun j => by
    have e : η (j + 1) = η j * 4⁻¹ := by simp only [η]; rw [pow_succ]; ring
    simp only [b]; rw [e, Real.mul_rpow (hη0 j).le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4⁻¹),
      Real.inv_rpow (by norm_num : (0:ℝ) ≤ 4), inv_inv]
    ring
  have htq : ∀ i, t (i + 1) = t i * (a i * q) := fun i => by
    simp only [t]; rw [Finset.prod_range_succ, hbq]; ring
  have hsum : Summable t := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / q by positivity))] with n hn
    rw [Real.norm_of_nonneg (ht0 _), Real.norm_of_nonneg (ht0 _), htq]
    have : a n * q ≤ 1 / 2 := by
      simp only [a]; rw [pow_succ]
      have : (1 / 2 : ℝ) ^ n * q < 1 := by rw [lt_div_iff₀ (by positivity)] at hn; linarith
      nlinarith
    nlinarith [ht0 n]
  set S := ∑' i, t i
  refine ⟨S, fun x hx => ?_⟩
  have hc1 : Continuous (fun x : R2 => x 1) := (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hcoord : ∀ y z : R2, |y 1 - z 1| ≤ ‖y - z‖ := fun y z => by
    have := abs_coord_R2 (y - z) 1; simpa using this
  have hsub : Metric.closedBall x (2 * ρ') ⊆ {x | |x 1 - c0| < 2 * δ} := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    show |y 1 - c0| < 2 * δ
    have := hcoord y x
    calc |y 1 - c0| ≤ |y 1 - x 1| + |x 1 - c0| := by
          rw [show y 1 - c0 = (y 1 - x 1) + (x 1 - c0) by ring]; exact abs_add_le _ _
      _ < 2 * δ := by linarith
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall x (2 * ρ')).exists_bound_of_continuousOn
    (hu.continuousOn.mono hsub)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  set R : ℕ → ℝ := fun j => ρ' * (2 - 2 * (1 / 2) ^ j)
  have hR2 : ∀ j, R j ≤ 2 * ρ' := fun j => by
    simp only [R]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
  have hRs : ∀ j, R (j + 1) = R j + r j := fun j => by simp only [R, r]; rw [pow_succ]; ring
  have claim : ∀ n j, ∀ z ∈ Metric.closedBall x (R j), ‖u z‖ ≤ Gs a b M j n := by
    intro n; induction n with
    | zero =>
      intro j z hz
      simp only [Gs]
      exact (hM0 z (Metric.closedBall_subset_closedBall (hR2 j) hz)).trans (le_max_left _ _)
    | succ n ih =>
      intro j z hz
      simp only [Gs]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hz1 : |z 1 - c0| ≤ 3 * δ / 2 := by
        have := hcoord z x
        calc |z 1 - c0| ≤ |z 1 - x 1| + |x 1 - c0| := by
              rw [show z 1 - c0 = (z 1 - x 1) + (x 1 - c0) by ring]; exact abs_add_le _ _
          _ ≤ 3 * δ / 2 := by linarith [hR2 j]
      have hrj : r j ≤ ρ' := by
        simp only [r]
        have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hT := Gs_nonneg a b M ha0 hb0 hM n (j + 1)
      have hstep := step_bound u c0 (r j) (hr0 j) z (hA (r j) (hr0 j) hrj z hz1) (η j)
        (Gs a b M (j + 1) n) (|C| * (η j) ^ (-β)) (hη0 j) hT (by positivity) (fun y hy => by
          rw [Metric.mem_closedBall, dist_eq_norm] at hy
          have hyx : ‖y - x‖ ≤ R (j + 1) := by
            rw [hRs]
            calc ‖y - x‖ = ‖(y - z) + (z - x)‖ := by rw [sub_add_sub_cancel]
              _ ≤ ‖y - z‖ + ‖z - x‖ := norm_add_le _ _
              _ ≤ r j + R j := by linarith
              _ = R j + r j := by ring
          split_ifs with h
          · exact ih (j + 1) y (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hyx)
          · push_neg at h
            have hy1 : |y 1 - c0| < 2 * δ := by
              have := hcoord y x
              calc |y 1 - c0| ≤ |y 1 - x 1| + |x 1 - c0| := by
                    rw [show y 1 - c0 = (y 1 - x 1) + (x 1 - c0) by ring]; exact abs_add_le _ _
                _ < 2 * δ := by linarith [hR2 (j + 1)]
            have hne : y 1 ≠ c0 := fun h' => by
              rw [h', sub_self, abs_zero] at h; linarith [hη0 j]
            refine (hb y hy1 hne).trans ?_
            calc C * |y 1 - c0| ^ (-β) ≤ |C| * |y 1 - c0| ^ (-β) := by
                  gcongr; exact le_abs_self C
              _ ≤ |C| * (η j) ^ (-β) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_nonpos (z := -β) (hη0 j) h.le (by linarith)) (abs_nonneg C))
      refine hstep.trans (le_of_eq ?_)
      have e1 : 8 * η j / (Real.pi * r j) = a j := by
        simp only [η, r, a]
        rw [show (1 / 4 : ℝ) ^ j = (1 / 2) ^ j * (1 / 2) ^ j by rw [← mul_pow]; norm_num, pow_succ]
        field_simp
        ring
      rw [e1]
  have hx0 : x ∈ Metric.closedBall x (R 0) := by
    simp [R]
  have hfin : ∀ n, ‖u x‖ ≤ S + (1 / 2) ^ n * M := fun n => by
    have h := claim n 0 x hx0
    rw [Gs_eq] at h
    simp only [zero_add] at h
    refine h.trans (add_le_add ?_ ?_)
    · exact Summable.sum_le_tsum (Finset.range n) (fun i _ => ht0 i) hsum
    · gcongr
      calc ∏ l ∈ Finset.range n, a l ≤ ∏ _l ∈ Finset.range n, (1 / 2 : ℝ) :=
            Finset.prod_le_prod (fun l _ => ha0 l) fun l _ => by
              simp only [a]; exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = (1 / 2) ^ n := by simp
  have hlim : Tendsto (fun n : ℕ => S + (1 / 2 : ℝ) ^ n * M) atTop (𝓝 (S + 0 * M)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M)
  have := ge_of_tendsto hlim (Eventually.of_forall hfin)
  simpa using this
