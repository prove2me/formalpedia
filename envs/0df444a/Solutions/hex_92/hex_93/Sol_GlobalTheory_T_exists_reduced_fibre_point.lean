-- Prove2me | solution 1 for GlobalTheory.T.exists_reduced_fibre_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:41:23.116485+00:00
-- url     : https://prove2.me/submissions/35880e1d-fd7f-4e0c-afb7-8fb062322d96

import Mathlib
import Definitions.hex_80.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePoint
import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_a7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedFibrePointStatement
import Theorems.hex_14.hex_fc.Thm_GlobalTheory_exists_reducedSpecialFibre_of_not_mem_basicOpen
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (Z : Scheme.{0}) (f : Z ⟶ Spec (.of O)) (z : Z),
  z ∉ Z.basicOpen (f.appTop.hom ((Scheme.ΓSpecIso (.of O)).inv.hom ϖ)) → ∃ y : reducedSpecialFibre f, reducedSpecialι f y = z := by
  first | exact @GlobalTheory.exists_reducedSpecialFibre_of_not_mem_basicOpen | exact GlobalTheory.exists_reducedSpecialFibre_of_not_mem_basicOpen | (intros; apply GlobalTheory.exists_reducedSpecialFibre_of_not_mem_basicOpen <;> assumption)
end _root_.GlobalTheory.T
