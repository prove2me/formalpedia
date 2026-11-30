-- Prove2me | solution 1 for Auto.aux_leftBumpOne_energy_tonelli
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:44:52.985262+00:00
-- url     : https://prove2.me/submissions/dabaee12-ddaf-4766-a9e9-d8c18305ba56

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_4e.hex_20.Thm_Auto_aux_leftBumpOne_joint_measurable_twistedAverageAtScale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (psi : SchwartzMap ℝ ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ) (k : ℤ) :
    (∫⁻ x,
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
          (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) =
      ∫⁻ t in Set.Icc (1 : ℝ) 2,
        eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
          (fun i y ↦ f i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹ := by
  let H : EuclideanSpace ℝ (Fin n) → ℝ → ℝ≥0∞ := fun x t ↦
    ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
      (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  have hjoint : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        twistedAverageAtScale ((2 : ℝ) ^ k * z.2) (fun q ↦ psi q)
          (fun i y ↦ f i y) z.1)
      (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) := by
    exact (aux_leftBumpOne_joint_measurable_twistedAverageAtScale psi f ((2 : ℝ) ^ k)
      |>.comp_measurable measurable_swap).aestronglyMeasurable
  have hHmeas : AEMeasurable (Function.uncurry H)
      (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) := by
    have hweight : AEMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ENNReal.ofReal z.2⁻¹)
        (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) :=
      ((measurable_inv.comp measurable_snd).ennreal_ofReal).aemeasurable
    change AEMeasurable
      ((fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ‖twistedAverageAtScale ((2 : ℝ) ^ k * z.2) (fun q ↦ psi q)
          (fun i y ↦ f i y) z.1‖ₑ ^ (2 : ℝ)) *
        fun z ↦ ENNReal.ofReal z.2⁻¹) _
    exact (hjoint.enorm.pow_const _).mul hweight
  have hswap := lintegral_lintegral_swap hHmeas
  rw [show (fun x ↦ ∫⁻ t in Set.Icc (1 : ℝ) 2,
      ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
        (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) =
      fun x ↦ ∫⁻ t in Set.Icc (1 : ℝ) 2, H x t by rfl]
  rw [hswap]
  change (∫⁻ t in Set.Icc (1 : ℝ) 2,
    ∫⁻ x, ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
      (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) = _
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Icc] with t ht
  rw [lintegral_mul_const' (ENNReal.ofReal t⁻¹)
    (fun x ↦ ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
      (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ)) ENNReal.ofReal_ne_top]
  have hnorm : eLpNorm
      (fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
        (fun i y ↦ f i y) x) 2 volume ^ (2 : ℝ) =
      ∫⁻ x, ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
        (fun i y ↦ f i y) x‖ₑ ^ (2 : ℝ) := by
    simpa [ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (μ := volume)
        (f := fun x ↦ twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ psi q)
          (fun i y ↦ f i y) x) (p := (2 : NNReal)) (by norm_num))
  rw [← hnorm]
end Auto
