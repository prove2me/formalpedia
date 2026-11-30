-- Prove2me | solution 1 for Auto.aux_leftBumpOne_local_variation_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:56.412467+00:00
-- url     : https://prove2.me/submissions/fac221a6-b232-452c-a887-ed562e3f2632

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_fd.hex_a6.Thm_Auto_aux_leftBumpOne_pointwise_local_product
public import Theorems.hex_7d.hex_13.Thm_Auto_aux_leftBumpOne_lp_chain_energy_eq_lintegral
public import Theorems.hex_61.hex_1a.Thm_Auto_aux_leftBumpOne_energy_inner_aemeasurable
public import Theorems.hex_78.hex_89.Thm_Auto_aux_leftBumpOne_energy_tonelli
public import Theorems.hex_1d.hex_61.Thm_Auto_aux_leftBumpOne_lintegral_sqrt_mul_sqrt_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (phi tau : SchwartzMap ℝ ℝ) (htau : (tau : ℝ → ℝ) = aux_tBump phi)
    (f : ReductionNormalizedTuple n) (J : ℕ) (k : ℤ) :
    (finiteVariationSeminorm
      (fun s : aux_dyadicInterval k ↦
        aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J) ^ (2 : ℝ) ≤
      8 *
        (∫⁻ t in Set.Icc (1 : ℝ) 2,
          eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ phi q)
            (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^
          ((2 : ℝ)⁻¹) *
        (∫⁻ t in Set.Icc (1 : ℝ) 2,
          eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
            (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹) ^
          ((2 : ℝ)⁻¹) := by
  let P : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ∫⁻ t in Set.Icc (1 : ℝ) 2,
      ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ phi q)
        (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  let Q : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ∫⁻ t in Set.Icc (1 : ℝ) 2,
      ‖twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
        (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  let Rphi : ℝ≥0∞ := ∫⁻ t in Set.Icc (1 : ℝ) 2,
    eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ phi q)
      (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  let Rtau : ℝ≥0∞ := ∫⁻ t in Set.Icc (1 : ℝ) 2,
    eLpNorm (twistedAverageAtScale ((2 : ℝ) ^ k * t) (fun q ↦ tau q)
      (fun i y ↦ f.1 i y)) 2 volume ^ (2 : ℝ) * ENNReal.ofReal t⁻¹
  have hPmeas : AEMeasurable P volume := by
    simpa only [P] using aux_leftBumpOne_energy_inner_aemeasurable phi f.1 k
  have hQmeas : AEMeasurable Q volume := by
    simpa only [Q] using aux_leftBumpOne_energy_inner_aemeasurable tau f.1 k
  have hPtonelli : (∫⁻ x, P x) = Rphi := by
    simpa only [P, Rphi] using aux_leftBumpOne_energy_tonelli phi f.1 k
  have hQtonelli : (∫⁻ x, Q x) = Rtau := by
    simpa only [Q, Rtau] using aux_leftBumpOne_energy_tonelli tau f.1 k
  have hholder := aux_leftBumpOne_lintegral_sqrt_mul_sqrt_le volume P Q hPmeas hQmeas
  have hchain (u : {v : Fin (J + 1) → aux_dyadicInterval k // Monotone v}) :
      (∑ j : Fin J,
        ‖aux_leftBumpOne_averageLp hn phi f (u.1 j.succ) -
          aux_leftBumpOne_averageLp hn phi f (u.1 j.castSucc)‖ₑ ^ (2 : ℝ)) ≤
        8 * Rphi ^ ((2 : ℝ)⁻¹) * Rtau ^ ((2 : ℝ)⁻¹) := by
    have hpoint (x : EuclideanSpace ℝ (Fin n)) :
        (∑ j : Fin J,
          ‖twistedAverageAtScale (u.1 j.succ) (fun q ↦ phi q) (fun i y ↦ f.1 i y) x -
            twistedAverageAtScale (u.1 j.castSucc) (fun q ↦ phi q)
              (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ)) ≤
          8 * (P x ^ ((2 : ℝ)⁻¹) * Q x ^ ((2 : ℝ)⁻¹)) := by
      have h := aux_leftBumpOne_pointwise_local_product phi f.1 x J k u.1 u.2
      rw [← htau] at h
      simpa only [P, Q, mul_assoc] using h
    have hpointInt :
        (∫⁻ x,
          ∑ j : Fin J,
            ‖twistedAverageAtScale (u.1 j.succ) (fun q ↦ phi q)
                (fun i y ↦ f.1 i y) x -
              twistedAverageAtScale (u.1 j.castSucc) (fun q ↦ phi q)
                (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ)) ≤
          ∫⁻ x, 8 * (P x ^ ((2 : ℝ)⁻¹) * Q x ^ ((2 : ℝ)⁻¹)) := by
      apply lintegral_mono
      exact hpoint
    calc
      (∑ j : Fin J,
        ‖aux_leftBumpOne_averageLp hn phi f (u.1 j.succ) -
          aux_leftBumpOne_averageLp hn phi f (u.1 j.castSucc)‖ₑ ^ (2 : ℝ)) =
          ∫⁻ x,
            ∑ j : Fin J,
              ‖twistedAverageAtScale (u.1 j.succ) (fun q ↦ phi q)
                  (fun i y ↦ f.1 i y) x -
                twistedAverageAtScale (u.1 j.castSucc) (fun q ↦ phi q)
                  (fun i y ↦ f.1 i y) x‖ₑ ^ (2 : ℝ) :=
        aux_leftBumpOne_lp_chain_energy_eq_lintegral hn phi f J k u.1 u.2
      _ ≤ ∫⁻ x, 8 * (P x ^ ((2 : ℝ)⁻¹) * Q x ^ ((2 : ℝ)⁻¹)) := hpointInt
      _ = 8 * ∫⁻ x, P x ^ ((2 : ℝ)⁻¹) * Q x ^ ((2 : ℝ)⁻¹) := by
        rw [lintegral_const_mul' 8 _ (by norm_num)]
      _ ≤ 8 * ((∫⁻ x, P x) ^ ((2 : ℝ)⁻¹) *
          (∫⁻ x, Q x) ^ ((2 : ℝ)⁻¹)) := by gcongr
      _ = 8 * Rphi ^ ((2 : ℝ)⁻¹) * Rtau ^ ((2 : ℝ)⁻¹) := by
        rw [hPtonelli, hQtonelli]
        ring
  have hroot : finiteVariationSeminorm
      (fun s : aux_dyadicInterval k ↦ aux_leftBumpOne_averageLp hn phi f (s : ℝ)) 2 J ≤
      (8 * Rphi ^ ((2 : ℝ)⁻¹) * Rtau ^ ((2 : ℝ)⁻¹)) ^ ((2 : ℝ)⁻¹) := by
    rw [finiteVariationSeminorm]
    apply iSup_le
    intro u
    have h := ENNReal.rpow_le_rpow (hchain u) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    simpa only [← enorm_eq_nnnorm] using h
  have hsquare := ENNReal.rpow_le_rpow hroot (by norm_num : (0 : ℝ) ≤ 2)
  have hright :
      ((8 * Rphi ^ ((2 : ℝ)⁻¹) * Rtau ^ ((2 : ℝ)⁻¹)) ^ ((2 : ℝ)⁻¹)) ^ (2 : ℝ) =
        8 * Rphi ^ ((2 : ℝ)⁻¹) * Rtau ^ ((2 : ℝ)⁻¹) := by
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hright] at hsquare
  exact hsquare
end Auto
