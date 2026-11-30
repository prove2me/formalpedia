-- Prove2me | solution 1 for Auto.aux_reductionGaussianExpansion_pair_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:51:29.649312+00:00
-- url     : https://prove2.me/submissions/ec549496-74ef-4559-a6c1-426d885237d4

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_7d.hex_bc.Thm_Auto_aux_reductionGaussianExpansion_weight_split
public import Theorems.hex_23.hex_2f.Thm_Auto_aux_gaussianDomination_gaussianRescale_nonneg
public import Theorems.hex_8a.hex_ef.Thm_Auto_aux_gaussianDomination_weight_summable
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product
public import Theorems.hex_d9.hex_29.Thm_Auto_gaussianDomination


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    scaledBracketBumpReal (7 / 6 : ℝ) (p 0 j) ((W u v).1) *
        scaledBracketBumpReal (7 / 6 : ℝ) (p 1 j) ((W u v).2) ≤
      (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) *
        ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v := by
  let f0 : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 6)) *
      gaussianRescale ((2 : ℝ) ^ a * p 0 j) ((W u v).1)
  let f1 : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 6)) *
      gaussianRescale ((2 : ℝ) ^ a * p 1 j) ((W u v).2)
  have hp0 : 0 < p 0 j := aux_spacedSequence_pos (hp 0) j
  have hp1 : 0 < p 1 j := aux_spacedSequence_pos (hp 1) j
  have hsixth (a : ℕ) : (1 - (7 / 6 : ℝ)) * (a : ℝ) = -((a : ℝ) / 6) := by
    ring
  have hbr0 := gaussianDomination (7 / 6 : ℝ) (p 0 j) ((W u v).1)
    (by norm_num) hp0
  have hbr1 := gaussianDomination (7 / 6 : ℝ) (p 1 j) ((W u v).2)
    (by norm_num) hp1
  have hbr0' : scaledBracketBumpReal (7 / 6 : ℝ) (p 0 j) ((W u v).1) ≤
      C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ) * ∑' a : ℕ, f0 a := by
    simpa [f0, hsixth] using hbr0
  have hbr1' : scaledBracketBumpReal (7 / 6 : ℝ) (p 1 j) ((W u v).2) ≤
      C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ) * ∑' a : ℕ, f1 a := by
    simpa [f1, hsixth] using hbr1
  have hf0 : Summable f0 := by
    simpa [f0, hsixth] using
      aux_gaussianDomination_weight_summable (7 / 6 : ℝ) (p 0 j) ((W u v).1)
        (by norm_num) hp0
  have hf1 : Summable f1 := by
    simpa [f1, hsixth] using
      aux_gaussianDomination_weight_summable (7 / 6 : ℝ) (p 1 j) ((W u v).2)
        (by norm_num) hp1
  have hf0nonneg (a : ℕ) : 0 ≤ f0 a := by
    dsimp [f0]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianDomination_gaussianRescale_nonneg
        (mul_pos (pow_pos (by norm_num) _) hp0) _)
  have hf1nonneg (a : ℕ) : 0 ≤ f1 a := by
    dsimp [f1]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianDomination_gaussianRescale_nonneg
        (mul_pos (pow_pos (by norm_num) _) hp1) _)
  have hprod : Summable (fun m : Fin 2 → ℕ => f0 (m 0) * f1 (m 1)) :=
    aux_summable_finTwo_product hf0nonneg hf1nonneg hf0 hf1
  have hprodPair : Summable (fun z : ℕ × ℕ => f0 z.1 * f1 z.2) := by
    refine (aux_finTwoNatEquivProd.symm.summable_iff
      (f := fun m : Fin 2 → ℕ => f0 (m 0) * f1 (m 1))).mpr ?_
    exact hprod
  have hprodEq : (∑' a : ℕ, f0 a) * (∑' a : ℕ, f1 a) =
      ∑' m : Fin 2 → ℕ, f0 (m 0) * f1 (m 1) := by
    calc
      (∑' a : ℕ, f0 a) * (∑' a : ℕ, f1 a) =
          ∑' z : ℕ × ℕ, f0 z.1 * f1 z.2 := hf0.tsum_mul_tsum hf1 hprodPair
      _ = ∑' m : Fin 2 → ℕ, f0 (m 0) * f1 (m 1) := by
        simpa [aux_finTwoNatEquivProd] using
          (aux_finTwoNatEquivProd.symm.tsum_eq
            (fun m : Fin 2 → ℕ => f0 (m 0) * f1 (m 1)))
  have hterm (m : Fin 2 → ℕ) : f0 (m 0) * f1 (m 1) =
      gaussianExpansionWeight m *
        twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v := by
    rw [aux_reductionGaussianExpansion_weight_split]
    simp only [twoDimensionalGaussian, gaussianExpansionPair]
    dsimp [f0, f1]
    ring_nf
  have hseriesEq : (∑' a : ℕ, f0 a) * (∑' a : ℕ, f1 a) =
      ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
        twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v := by
    rw [hprodEq]
    exact tsum_congr hterm
  have hcoeffnonneg : 0 ≤ C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ) := by
    rw [C_gaussianDomination]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)
  have hsum0 : 0 ≤ ∑' a : ℕ, f0 a := tsum_nonneg hf0nonneg
  have hpow : Real.rpow 2 (7 / 6 : ℝ) * Real.rpow 2 (7 / 6 : ℝ) ≤ 8 := by
    have hle : (7 / 6 : ℝ) + 7 / 6 ≤ 3 := by norm_num
    calc
      Real.rpow 2 (7 / 6 : ℝ) * Real.rpow 2 (7 / 6 : ℝ) =
          Real.rpow 2 ((7 / 6 : ℝ) + 7 / 6) :=
        (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ Real.rpow 2 (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = 8 := by norm_num
  have hcoeff :
      (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ)) *
        (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ)) ≤
      (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) := by
    calc
      (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ)) *
          (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ)) =
          (Real.rpow 2 (7 / 6 : ℝ) * Real.rpow 2 (7 / 6 : ℝ)) *
            C_gaussianDomination ^ (2 : ℕ) := by ring
      _ ≤ 8 * C_gaussianDomination ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) := by norm_num
  have hseriesnonneg : 0 ≤ ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
      twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v := by
    rw [← hseriesEq]
    exact mul_nonneg (tsum_nonneg hf0nonneg) (tsum_nonneg hf1nonneg)
  calc
    scaledBracketBumpReal (7 / 6 : ℝ) (p 0 j) ((W u v).1) *
        scaledBracketBumpReal (7 / 6 : ℝ) (p 1 j) ((W u v).2) ≤
        (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ) * ∑' a : ℕ, f0 a) *
          scaledBracketBumpReal (7 / 6 : ℝ) (p 1 j) ((W u v).2) :=
      mul_le_mul_of_nonneg_right hbr0'
        (aux_scaledBracketBumpReal_nonneg _ _ _ hp1)
    _ ≤ (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ) * ∑' a : ℕ, f0 a) *
        (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ) * ∑' a : ℕ, f1 a) :=
      mul_le_mul_of_nonneg_left hbr1' (mul_nonneg hcoeffnonneg hsum0)
    _ = ((C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ)) *
        (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ))) *
          ((∑' a : ℕ, f0 a) * ∑' a : ℕ, f1 a) := by ring
    _ = ((C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ)) *
        (C_gaussianDomination * Real.rpow 2 (7 / 6 : ℝ))) *
          (∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
            twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v) := by
      rw [hseriesEq]
    _ ≤ (2 : ℝ) ^ (3 : ℕ) * C_gaussianDomination ^ (2 : ℕ) *
        ∑' m : Fin 2 → ℕ, gaussianExpansionWeight m *
          twoDimensionalGaussian (fun r => gaussianExpansionPair p m r j) u v :=
      mul_le_mul_of_nonneg_right hcoeff hseriesnonneg
end Auto
