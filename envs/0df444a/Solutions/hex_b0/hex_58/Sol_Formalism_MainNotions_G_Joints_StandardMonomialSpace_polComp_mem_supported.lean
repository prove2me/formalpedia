-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.polComp_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:44.899388+00:00
-- url     : https://prove2.me/submissions/7871543d-e253-4270-a374-aa58b804dc81

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_df.hex_13.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_suppProj_mem_supported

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
theorem _root_.solution (R : Type) [CommRing R] {ι : Type} (n : ℕ) (d : ι → ℕ)
    (A : MvPolynomial (ι × Fin n) R) (s : Set (ι × Fin n)) (hA : A ∈ supported R s) :
    polComp R n d A ∈ supported R s := by
  exact suppProj_mem_supported R _ A s hA
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
