-- Prove2me | solution 1 for PI.AprimeInfW.cong_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:58.86274+00:00
-- url     : https://prove2.me/submissions/fb50ba82-ad87-4192-babd-8c30d9f418e5

import Mathlib
import Definitions.hex_f4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MpOfIsomProd
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
import Theorems.hex_ea.hex_22.Thm_PI_AprimeInfW_congH_spec
import Theorems.hex_b2.hex_88.Thm_PI_AprimeInfW_map_mulL
import Theorems.hex_ba.hex_20.Thm_PI_AprimeInfW_map_mulR
import Theorems.hex_b9.hex_44.Thm_PI_AprimeInfW_mulLC_apply
import Theorems.hex_85.hex_9b.Thm_PI_AprimeInfW_mulRC_apply
import Theorems.hex_53.hex_52.Thm_PI_AprimeInfW_psiLp_apply
import Theorems.hex_e0.hex_50.Thm_PI_AprimeInfW_psi_mp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
namespace PI.AprimeInfW
theorem _root_.solution {m : ℕ} {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
    (hH : ∀ t, (H t)ᴴ = H t) (hn : ∀ t, ∑ i, ∑ j, ‖H t i j‖ ^ 2 = ‖t‖ ^ 2)
    (hs : ∀ M : Matrix (Fin m) (Fin m) ℂ, Mᴴ = M → ∃ t, H t = M) (B : Matrix (Fin m) (Fin m) ℂ)
    (hB : B.det ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ η)).map (congH H hH hn hs B) =
      ENNReal.ofReal (Complex.normSq B.det ^ m)⁻¹ • volume := by
  set C := congH H hH hn hs B with hCdef
  have hspec : ∀ s, H (C s) = Bᴴ * H s * B := congH_spec H hH hn hs B
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have hBh : IsUnit Bᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact isUnit_iff_ne_zero.2 (star_ne_zero.2 hB)
  have canc : ∀ X : Matrix (Fin m) (Fin m) ℂ, (Bᴴ)⁻¹ * (Bᴴ * X * B) * B⁻¹ = X := by
    intro X
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBu, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hBh, Matrix.one_mul]
  have hinjC : Function.Injective C := by
    intro a b hab
    apply inj_of_frob H hn
    have h1 := congrArg H hab
    rw [hspec, hspec] at h1
    rw [← canc (H a), h1, canc]
  have hdet : LinearMap.det C ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 hinjC)
  have hC := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ η))) hdet
  set c := ENNReal.ofReal |(LinearMap.det C)⁻¹| with hc

  set mR : EuclideanSpace ℝ (Fin m × Fin m × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin m × Bool) :=
    (reimE (r := m) (m := m)).toLinearMap ∘ₗ ((mulRC (r := m) B).restrictScalars ℝ) ∘ₗ
      (reimE (r := m) (m := m)).symm.toLinearMap with hmR
  set mL : EuclideanSpace ℝ (Fin m × Fin m × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin m × Bool) :=
    (reimE (r := m) (m := m)).toLinearMap ∘ₗ ((mulLC (c := m) Bᴴ).restrictScalars ℝ) ∘ₗ
      (reimE (r := m) (m := m)).symm.toLinearMap with hmL
  have hmRf : (mR : _ → _) = fun y => reim (Matrix.of ((reimE (r := m) (m := m)).symm y) * B) := by
    funext y
    simp only [hmR, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars]
    rw [mulRC_apply]
    rfl
  have hmLf : (mL : _ → _) = fun y => reim (Bᴴ * Matrix.of ((reimE (r := m) (m := m)).symm y)) := by
    funext y
    simp only [hmL, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_restrictScalars]
    rw [mulLC_apply]
    rfl
  have hR : (volume : Measure (EuclideanSpace ℝ (Fin m × Fin m × Bool))).map mR =
      ENNReal.ofReal (Complex.normSq B.det ^ m)⁻¹ • volume := by
    rw [hmRf]; exact map_mulR B hB
  have hL : (volume : Measure (EuclideanSpace ℝ (Fin m × Fin m × Bool))).map mL =
      ENNReal.ofReal (Complex.normSq B.det ^ m)⁻¹ • volume := by
    rw [hmLf, map_mulL Bᴴ (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.2 hB), Matrix.det_conjTranspose,
      Complex.star_def, Complex.normSq_conj]
  have key : ∀ z : EuclideanSpace ℝ η × EuclideanSpace ℝ η, psiLp H (Prod.map C C z) = mL (mR (psiLp H z)) := by
    intro z
    rw [hmLf, hmRf]
    simp only [psiLp_apply, Prod.map_fst, Prod.map_snd, hspec]
    have e1 : ∀ M : Matrix (Fin m) (Fin m) ℂ, (reimE (r := m) (m := m)).symm (reim M) = M :=
      fun M => (reimE (r := m) (m := m)).symm_apply_apply M
    rw [e1, e1]
    congr 1
    show _ = Bᴴ * ((Complex.I • H z.1 + H z.2) * B)
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hmC : Measurable C := C.continuous_of_finiteDimensional.measurable
  have hmP := psi_mp H hH hn hs
  have hmRm : Measurable mR := mR.continuous_of_finiteDimensional.measurable
  have hmLm : Measurable mL := mL.continuous_of_finiteDimensional.measurable
  have lhs : (volume : Measure (EuclideanSpace ℝ η × EuclideanSpace ℝ η)).map (psiLp H ∘ Prod.map C C) =
      (c * c) • volume := by
    rw [← Measure.map_map hmP.measurable (hmC.prodMap hmC), Measure.volume_eq_prod,
      ← Measure.map_prod_map _ _ hmC hmC, hC, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      Measure.map_smul, ← Measure.volume_eq_prod, hmP.map_eq]
  have rhs : (volume : Measure (EuclideanSpace ℝ η × EuclideanSpace ℝ η)).map (psiLp H ∘ Prod.map C C) =
      (ENNReal.ofReal (Complex.normSq B.det ^ m)⁻¹ * ENNReal.ofReal (Complex.normSq B.det ^ m)⁻¹) • volume := by
    have : (psiLp H ∘ Prod.map C C) = mL ∘ mR ∘ psiLp H := funext key
    rw [this, ← Measure.map_map hmLm (hmRm.comp hmP.measurable), ← Measure.map_map hmRm hmP.measurable,
      hmP.map_eq, hR, Measure.map_smul, hL, smul_smul]
  have hball := lhs.symm.trans rhs
  have hv := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin m × Fin m × Bool)) => μ (Metric.ball 0 1)) hball
  simp only [Measure.smul_apply, smul_eq_mul] at hv
  have hpos : (volume : Measure (EuclideanSpace ℝ (Fin m × Fin m × Bool))) (Metric.ball 0 1) ≠ 0 :=
    (Metric.measure_ball_pos _ _ one_pos).ne'
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin m × Fin m × Bool))) (Metric.ball 0 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hcc := (ENNReal.mul_left_inj hpos hfin).1 hv
  have q0 : 0 ≤ (Complex.normSq B.det ^ m)⁻¹ := inv_nonneg.2 (pow_nonneg (Complex.normSq_nonneg _) _)
  rw [hc, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul q0,
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg q0 q0),
    mul_self_inj (abs_nonneg _) q0] at hcc
  rw [hC, hc, hcc]
end PI.AprimeInfW
