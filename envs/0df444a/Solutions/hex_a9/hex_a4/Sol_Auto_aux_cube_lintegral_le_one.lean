-- Prove2me | solution 1 for Auto.aux_cube_lintegral_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:08:25.526156+00:00
-- url     : https://prove2.me/submissions/e7b2dcc4-4fdc-4505-a7c6-75b67122f9cd

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_38.hex_f8.Thm_Auto_aux_lintegral_prod_le_eLpNorm_fintype
public import Theorems.hex_09.hex_9d.Thm_Auto_aux_measurePreserving_cubeShift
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
    ∫⁻ z : RealVector n,
      ‖(∏ h : Fin k → Fin 2, F (cubeShift n k hkn h u z)) ^
        (2 ^ min (n - k) 1)‖ₑ ∂volume ≤ 1 := by
  let a : ℝ := (2 ^ min (n - k) 1 : ℕ)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hcardpos : 0 < Fintype.card (Fin k → Fin 2) := by
    exact Fintype.card_pos_iff.mpr inferInstance
  let g : (Fin k → Fin 2) → RealVector n → ℝ≥0∞ :=
    fun h z => ‖F (cubeShift n k hkn h u z)‖ₑ ^ a
  have hg (h : Fin k → Fin 2) : AEMeasurable (g h) volume := by
    have hshift : Continuous (cubeShift n k hkn h u) := by
      unfold cubeShift
      fun_prop
    dsimp [g]
    exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
      (measurable_enorm.comp_aemeasurable
        ((hF.aux_continuous.comp hshift).aemeasurable))
  have hholder := aux_lintegral_prod_le_eLpNorm_fintype volume hcardpos g hg
  have hexponent :
      (Fintype.card (Fin k → Fin 2) : ℝ≥0∞) * ENNReal.ofReal a =
        ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) := by
    have hp : ((2 ^ k : ℕ) : ℝ≥0∞) *
        ((2 ^ min (n - k) 1 : ℕ) : ℝ≥0∞) =
        ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_mul, ← pow_add]
    simpa [a, Fintype.card_fun] using hp
  have hshiftNorm (h : Fin k → Fin 2) :
      eLpNorm (fun z : RealVector n => F (cubeShift n k hkn h u z))
          ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume =
        eLpNorm F ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume := by
    simpa [Function.comp_def] using
      (eLpNorm_comp_measurePreserving
        (g := F) (f := cubeShift n k hkn h u)
        hF.aux_continuous.aestronglyMeasurable
        (aux_measurePreserving_cubeShift n k hkn h u))
  have hnorm (h : Fin k → Fin 2) :
      eLpNorm (g h) (Fintype.card (Fin k → Fin 2) : ℝ≥0∞) volume = 1 := by
    change eLpNorm (fun z : RealVector n =>
      ‖F (cubeShift n k hkn h u z)‖ₑ ^ a)
        (Fintype.card (Fin k → Fin 2) : ℝ≥0∞) volume = 1
    calc
      eLpNorm (fun z : RealVector n => ‖F (cubeShift n k hkn h u z)‖ₑ ^ a)
          (Fintype.card (Fin k → Fin 2) : ℝ≥0∞) volume =
          eLpNorm (fun z : RealVector n => F (cubeShift n k hkn h u z))
            ((Fintype.card (Fin k → Fin 2) : ℝ≥0∞) * ENNReal.ofReal a) volume ^ a :=
        eLpNorm_enorm_rpow _ ha
      _ = eLpNorm (fun z : RealVector n => F (cubeShift n k hkn h u z))
            ((2 ^ (k + min (n - k) 1) : ℕ) : ℝ≥0∞) volume ^ a := by
          rw [hexponent]
      _ = 1 := by
          rw [hshiftNorm h, hFnorm]
          simp
  calc
    (∫⁻ z : RealVector n,
      ‖(∏ h : Fin k → Fin 2, F (cubeShift n k hkn h u z)) ^
        (2 ^ min (n - k) 1)‖ₑ ∂volume) =
        ∫⁻ z : RealVector n, ∏ h : Fin k → Fin 2, g h z ∂volume := by
          apply lintegral_congr
          intro z
          symm
          dsimp [g]
          rw [ENNReal.prod_rpow_of_nonneg ha.le, ENNReal.rpow_natCast, enorm_pow]
          congr 1
          simp [enorm_eq_nnnorm]
    _ ≤ ∏ h : Fin k → Fin 2,
        eLpNorm (g h) (Fintype.card (Fin k → Fin 2) : ℝ≥0∞) volume := hholder
    _ = 1 := by
      simp_rw [hnorm]
      simp
end Auto
