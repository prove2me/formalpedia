-- Prove2me | solution 1 for Auto.aux_cube_corner_lintegral_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:15:33.395261+00:00
-- url     : https://prove2.me/submissions/72e5f5ef-60c7-4f36-aac3-e5ac5c1944d7

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_fe.hex_82.Thm_Auto_aux_concatVectorEquiv_apply
public import Theorems.hex_2f.hex_b5.Thm_Auto_aux_measurePreserving_concatVector
public import Theorems.hex_e8.hex_8d.Thm_Auto_aux_concat_cubeCorner_eq_cubeShift
public import Theorems.hex_a9.hex_a4.Thm_Auto_aux_cube_lintegral_le_one
public import Theorems.hex_c5.hex_74.Thm_Auto_MemW0_aux_continuous


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (n k : ℕ) (hkn : k ≤ n)
    (F : RealVector n → ℝ) (hF : MemW0 F)
    (hFnorm : eLpNorm F ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume = 1)
    (u : RealVector k) :
    ∫⁻ y : RealVector k, ∫⁻ x : RealVector (n - k),
      ‖(∏ h : Fin k → Fin 2,
        F (concatVector n k hkn (cubeCorner (y, y + u) h) x)) ^
        (2 ^ min (n - k) 1)‖ₑ ∂volume ∂volume ≤ 1 := by
  let B : RealVector n → ℝ≥0∞ := fun z =>
    ‖(∏ h : Fin k → Fin 2, F (cubeShift n k hkn h u z)) ^
      (2 ^ min (n - k) 1)‖ₑ
  have hshiftCont (h : Fin k → Fin 2) : Continuous (cubeShift n k hkn h u) := by
    unfold cubeShift
    fun_prop
  have hprodCont : Continuous (fun z : RealVector n =>
      ∏ h : Fin k → Fin 2, F (cubeShift n k hkn h u z)) := by
    apply continuous_finsetProd Finset.univ
    intro h _
    exact hF.aux_continuous.comp (hshiftCont h)
  have hBmeas : Measurable B := by
    dsimp [B]
    exact (hprodCont.pow _).enorm.measurable
  let C : RealVector k × RealVector (n - k) → ℝ≥0∞ := fun p =>
    ‖(∏ h : Fin k → Fin 2,
      F (concatVector n k hkn (cubeCorner (p.1, p.1 + u) h) p.2)) ^
      (2 ^ min (n - k) 1)‖ₑ
  have hCeq : C = B ∘ aux_concatVectorEquiv n k hkn := by
    funext p
    rcases p with ⟨y, x⟩
    simp only [B, C, Function.comp_apply, aux_concatVectorEquiv_apply]
    congr 3
    funext h
    congr 1
    exact aux_concat_cubeCorner_eq_cubeShift n k hkn y u x h
  have hCmeas : Measurable C := by
    rw [hCeq]
    exact hBmeas.comp (aux_concatVectorEquiv n k hkn).measurable
  change ∫⁻ y : RealVector k, ∫⁻ x : RealVector (n - k), C (y, x) ∂volume ∂volume ≤ 1
  calc
    (∫⁻ y : RealVector k, ∫⁻ x : RealVector (n - k), C (y, x) ∂volume ∂volume) =
        ∫⁻ p : RealVector k × RealVector (n - k), C p ∂volume := by
          simpa only [Measure.volume_eq_prod] using
            (lintegral_prod C hCmeas.aemeasurable).symm
    _ = ∫⁻ z : RealVector n, B z ∂volume := by
          rw [hCeq]
          exact (aux_measurePreserving_concatVector n k hkn).lintegral_comp hBmeas
    _ ≤ 1 := aux_cube_lintegral_le_one n k hkn F hF hFnorm u
end Auto
