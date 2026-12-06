-- Prove2me | solution 1 for GlobalTheory.T.algClosed_principally_polarized_hasTheta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:31:06.705054+00:00
-- url     : https://prove2.me/submissions/258f6a9d-5dd0-4ab9-ace7-0019a5e10454

import Mathlib
import Definitions.hex_73.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedPrincipallyPolarizedHasTheta
import Mathlib
import Definitions.hex_9f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCompOfIsGrpPullback
import Definitions.hex_34.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosedPrincipallyPolarizedHasThetaStatement
import Theorems.hex_b9.hex_3c.Thm_GlobalTheory_ThetaAlgClosed_hasTheta_of_isAlgClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (P : PPAS (Sp Ω)), P.HasTheta := by
  first | exact @GlobalTheory.ThetaAlgClosed.hasTheta_of_isAlgClosed | exact GlobalTheory.ThetaAlgClosed.hasTheta_of_isAlgClosed | (intros; apply GlobalTheory.ThetaAlgClosed.hasTheta_of_isAlgClosed <;> assumption)
end _root_.GlobalTheory.T
