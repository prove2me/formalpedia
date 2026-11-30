-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.lift_colStep_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:41:04.616996+00:00
-- url     : https://prove2.me/submissions/c548ef39-7c17-42fd-ae8c-3955253db536

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_da.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_wedgeR_map
import Theorems.hex_c4.hex_fa.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_contrR_map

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
theorem _root_.solution {n : ℕ} {P P' : Type} [CommRing P] [CommRing P'] (g : P →+* P') (c : ℤ) (hP hN : ℕ)
    (x : Fin n → P) (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    g (colStep c hP hN x K J) = colStep c hP hN (fun m => g (x m)) (fun J => g (K J)) J := by
  unfold colStep
  split_ifs
  · exact lift_wedgeR_map g x K J
  · exact lift_contrR_map g x K J
  · exact lift_contrR_map g x K J
  · exact lift_wedgeR_map g x K J
  · rfl
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
