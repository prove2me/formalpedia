-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_slot_gaussian_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:09.211125+00:00
-- url     : https://prove2.me/submissions/9edc468f-94ca-498f-8e63-0ba1fa8bd9a8

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_c4.hex_dd.Thm_Auto_aux_gaussianRescale_nonneg
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product
public import Theorems.hex_4c.hex_93.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_nat_eq_real
public import Theorems.hex_8a.hex_ef.Thm_Auto_aux_gaussianDomination_weight_summable
public import Theorems.hex_93.hex_a4.Thm_Auto_aux_scaledBracketBumpReal_exponent_reduce
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos
public import Theorems.hex_d9.hex_29.Thm_Auto_gaussianDomination


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    aux_kernelBracketProduct (p, u) j v ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          aux_dominatingGaussianTerm
            (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by
  let f0 : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 2)) *
      gaussianRescale ((2 : ℝ) ^ a * p 0 j) (W u v).1
  let f1 : ℕ → ℝ := fun a =>
    Real.rpow 2 (-((a : ℝ) / 2)) *
      gaussianRescale ((2 : ℝ) ^ a * p 1 j) (W u v).2
  have hp0 : 0 < p 0 j := aux_spacedSequence_pos (hp 0) j
  have hp1 : 0 < p 1 j := aux_spacedSequence_pos (hp 1) j
  have hhalf (a : ℕ) : (1 - (3 / 2 : ℝ)) * (a : ℝ) = -((a : ℝ) / 2) := by
    ring
  have hbr0 := gaussianDomination (3 / 2 : ℝ) (p 0 j) (W u v).1
    (by norm_num) hp0
  have hbr1 := gaussianDomination (3 / 2 : ℝ) (p 1 j) (W u v).2
    (by norm_num) hp1
  have hbr0' : scaledBracketBumpReal (3 / 2 : ℝ) (p 0 j) (W u v).1 ≤
      C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f0 a := by
    simpa [f0, hhalf] using hbr0
  have hbr1' : scaledBracketBumpReal (3 / 2 : ℝ) (p 1 j) (W u v).2 ≤
      C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f1 a := by
    simpa [f1, hhalf] using hbr1
  have hf0 : Summable f0 := by
    simpa [f0, hhalf] using
      aux_gaussianDomination_weight_summable (3 / 2 : ℝ) (p 0 j) (W u v).1
        (by norm_num) hp0
  have hf1 : Summable f1 := by
    simpa [f1, hhalf] using
      aux_gaussianDomination_weight_summable (3 / 2 : ℝ) (p 1 j) (W u v).2
        (by norm_num) hp1
  have hf0nonneg (a : ℕ) : 0 ≤ f0 a := by
    dsimp [f0]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hp0) _)
  have hf1nonneg (a : ℕ) : 0 ≤ f1 a := by
    dsimp [f1]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (aux_gaussianRescale_nonneg (mul_pos (pow_pos (by norm_num) _) hp1) _)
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
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by
    have hweight : aux_gaussianDominationWeight m =
        Real.rpow 2 (-((m 0 : ℕ) : ℝ) / 2) *
          Real.rpow 2 (-((m 1 : ℕ) : ℝ) / 2) := by
      unfold aux_gaussianDominationWeight aux_natPairWeight
      calc
        Real.rpow 2 (-((m 0 + m 1 : ℕ) : ℝ) / 2) =
            Real.rpow 2 (-((m 0 : ℕ) : ℝ) / 2 +
              -((m 1 : ℕ) : ℝ) / 2) := by
          congr 1
          push_cast
          ring
        _ = _ := Real.rpow_add (by norm_num) _ _
    rw [hweight]
    simp only [aux_dominatingGaussianTerm, twoDimensionalGaussian]
    dsimp [f0, f1]
    ring_nf
  have hseriesEq : (∑' a : ℕ, f0 a) * (∑' a : ℕ, f1 a) =
      ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by
    rw [hprodEq]
    exact tsum_congr hterm
  have hcoeffnonneg : 0 ≤ C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) := by
    rw [C_gaussianDomination]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by norm_num) _)
  have hsum0 : 0 ≤ ∑' a : ℕ, f0 a := tsum_nonneg hf0nonneg
  have hpow : Real.rpow 2 (3 / 2 : ℝ) * Real.rpow 2 (3 / 2 : ℝ) = 8 := by
    change (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8
    rw [← Real.rpow_add (by norm_num)]
    norm_num
  have hexp : Real.exp Real.pi * Real.exp Real.pi = Real.exp (2 * Real.pi) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcoeff :
      (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ)) *
        (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ)) =
      8 * Real.exp (2 * Real.pi) := by
    rw [C_gaussianDomination]
    calc
      (Real.exp Real.pi * Real.rpow 2 (3 / 2 : ℝ)) *
          (Real.exp Real.pi * Real.rpow 2 (3 / 2 : ℝ)) =
          (Real.exp Real.pi * Real.exp Real.pi) *
            (Real.rpow 2 (3 / 2 : ℝ) * Real.rpow 2 (3 / 2 : ℝ)) := by ring
      _ = _ := by rw [hexp, hpow]; ring
  calc
    aux_kernelBracketProduct (p, u) j v =
        scaledBracketBumpReal (2 : ℝ) (p 0 j) (W u v).1 *
          scaledBracketBumpReal (2 : ℝ) (p 1 j) (W u v).2 := by
      simp [aux_kernelBracketProduct, aux_caseTwo.scratch_scaledBracketBump_nat_eq_real]
    _ ≤ scaledBracketBumpReal (3 / 2 : ℝ) (p 0 j) (W u v).1 *
        scaledBracketBumpReal (2 : ℝ) (p 1 j) (W u v).2 :=
      mul_le_mul_of_nonneg_right
        (aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 (p 0 j) (W u v).1 hp0
          (by norm_num))
        (aux_scaledBracketBumpReal_nonneg _ _ _ hp1)
    _ ≤ scaledBracketBumpReal (3 / 2 : ℝ) (p 0 j) (W u v).1 *
        scaledBracketBumpReal (3 / 2 : ℝ) (p 1 j) (W u v).2 :=
      mul_le_mul_of_nonneg_left
        (aux_scaledBracketBumpReal_exponent_reduce (3 / 2 : ℝ) 2 (p 1 j) (W u v).2 hp1
          (by norm_num))
        (aux_scaledBracketBumpReal_nonneg _ _ _ hp0)
    _ ≤ (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f0 a) *
        scaledBracketBumpReal (3 / 2 : ℝ) (p 1 j) (W u v).2 :=
      mul_le_mul_of_nonneg_right hbr0'
        (aux_scaledBracketBumpReal_nonneg _ _ _ hp1)
    _ ≤ (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f0 a) *
        (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ) * ∑' a : ℕ, f1 a) :=
      mul_le_mul_of_nonneg_left hbr1' (mul_nonneg hcoeffnonneg hsum0)
    _ = ((C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ)) *
        (C_gaussianDomination * Real.rpow 2 (3 / 2 : ℝ))) *
          ((∑' a : ℕ, f0 a) * ∑' a : ℕ, f1 a) := by ring
    _ = (8 * Real.exp (2 * Real.pi)) *
          ((∑' a : ℕ, f0 a) * ∑' a : ℕ, f1 a) := by rw [hcoeff]
    _ = _ := by rw [hseriesEq]
end Auto.aux_caseThree
