-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.gaussianPartialTerm_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:07.010915+00:00
-- url     : https://prove2.me/submissions/3917d641-99b2-47f4-9ab1-ec54949d8dc2

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_f0.hex_68.Thm_Auto_aux_inductPositiveTerms_gaussianBase_memW0
public import Theorems.hex_9e.hex_a6.Thm_Auto_aux_inductPositiveTerms_memW0ConstMulNonneg
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_1c.hex_64.Thm_Auto_aux_memW0_finset_sum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms
namespace Auto.aux_inductPositiveTerms
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (c : ℝ) (hc : 0 ≤ c) (N : ℕ) (j : ℤ) :
    MemW0 (gaussianPartialTerm γ i ι w c N j) := by
  have hsum : MemW0 (fun x : RealVector γ.k × RealVector γ.k =>
      ∑ b ∈ w.B, gaussianBase γ i ι w b (finTwoNatEnum N) j x) := by
    apply aux_memW0_finset_sum
    intro b hb
    exact gaussianBase_memW0 γ i ι w b hb _ j
  have hscalar : 0 ≤ c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
      aux_gaussianDominationWeight (finTwoNatEnum N) := by
    exact mul_nonneg
      (mul_nonneg hc (Real.rpow_nonneg (by norm_num) _))
      (aux_gaussianDominationWeight_nonneg _)
  convert memW0ConstMulNonneg hsum
    (c * Real.rpow 2 (-((ι.1.1.natAbs : ℝ) / 2)) *
      aux_gaussianDominationWeight (finTwoNatEnum N)) hscalar using 1
  funext x
  unfold gaussianPartialTerm
  ring
end Auto.aux_inductPositiveTerms
