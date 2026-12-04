-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.wchart_pull_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:00.47148+00:00
-- url     : https://prove2.me/submissions/0b8ad992-6a06-4909-b19d-a8b3be911f5b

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
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution (L : LB X) (q : Y ⟶ X) (i : L.ι) (h : q ⁻¹ᵁ L.U i = ⊤) :
    ⊤ ≤ LB.wchart L (fun _ : PUnit => q) (fun _ => i) := by
  intro x _
  refine Set.mem_iInter.2 fun _ => ?_
  have : x ∈ q ⁻¹ᵁ L.U i := by rw [h]; trivial
  exact this
end GlobalTheory.ValConstOfPowEq
