-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:18:41.606767+00:00
-- url     : https://prove2.me/submissions/34165b07-2652-429d-b0e7-1ad0945845aa

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_95.hex_2c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (R : Type) [CommRing R] {ι : Type} (n : ℕ) (d : ι → ℕ) (A : MvPolynomial (ι × Fin n) R)
    (hA : A ∈ Pol R n d) : polComp R n d A = A := by
  exact suppProj_of_mem R _ A hA
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
