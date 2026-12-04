-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.res_top_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:50:56.973578+00:00
-- url     : https://prove2.me/submissions/0f4334ce-01e0-498b-8168-6d8ad3ab0ee3

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_e9.hex_e3.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_self__867440a50198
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
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution {X Y : Scheme.{0}} (g : Y ⟶ X) (k : ⊤ ≤ g ⁻¹ᵁ ⊤) (u : Γ(Y, g ⁻¹ᵁ ⊤)ˣ) :
    ((res k u : Γ(Y, ⊤)ˣ) : Γ(Y, ⊤)) = (u : Γ(Y, g ⁻¹ᵁ ⊤)) := by
  exact congrArg Units.val (res_self' (U := (⊤ : Y.Opens)) k u)
end GlobalTheory.ValConstOfPowEq
