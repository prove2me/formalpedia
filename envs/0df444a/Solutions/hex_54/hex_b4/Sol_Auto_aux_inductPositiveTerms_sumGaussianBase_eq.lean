-- Prove2me | solution 1 for Auto.aux_inductPositiveTerms.sumGaussianBase_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:32:22.592007+00:00
-- url     : https://prove2.me/submissions/0ad894bf-eca6-4a3e-8cdd-0fdd0fb04c61

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_30.hex_19.Thm_Auto_aux_inductPositiveTerms_gaussianBase_eq_outer_mul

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
    (m : Fin 2 → ℕ) (j : ℤ) (x : RealVector γ.k × RealVector γ.k) :
    (∑ b ∈ w.B, gaussianBase γ i ι w b m j x) =
      outerGaussianProduct γ i j x *
        ∑ b ∈ w.B,
          aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j (x.1 i, x.2 i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [gaussianBase_eq_outer_mul]
end Auto.aux_inductPositiveTerms
