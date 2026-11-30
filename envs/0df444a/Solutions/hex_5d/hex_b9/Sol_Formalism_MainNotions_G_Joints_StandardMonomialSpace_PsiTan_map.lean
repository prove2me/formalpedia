-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.PsiTan_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:31:50.102774+00:00
-- url     : https://prove2.me/submissions/1bb68a6c-513a-496b-9b66-1cefb2e5400a

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_e4.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_Psi_map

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
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {N r K : ℕ}
    (ka : Fin (N + 1) → Fin K → ℤ) (I : ℤ → Finset (Fin K)) :
    MvPolynomial.map f (PsiTan (r := r) R ka I) = PsiTan (r := r) R' ka I := by
  unfold PsiTan
  rw [map_rename, Psi_map]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
