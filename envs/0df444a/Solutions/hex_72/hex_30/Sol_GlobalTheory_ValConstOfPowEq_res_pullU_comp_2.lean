-- Prove2me | solution 2 for GlobalTheory.ValConstOfPowEq.res_pullU_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:31:45.285487+00:00
-- url     : https://prove2.me/submissions/6836293f-351f-46c3-89b1-861512bf8efe

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {X Y Z : Scheme.{0}}
theorem solution (g : Z ⟶ Y) (f : Y ⟶ X) (U : X.Opens) {W : Z.Opens}
    (h : W ≤ g ⁻¹ᵁ f ⁻¹ᵁ U) (x : Γ(X, U)ˣ) :
    res h (pullU g _ (pullU f U x)) = res (U := (g ≫ f) ⁻¹ᵁ U) h (pullU (g ≫ f) U x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
