-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists.dosetInd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:44.059089+00:00
-- url     : https://prove2.me/submissions/39535fb5-618f-4e9a-9175-e132ebce6513

import Mathlib
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsZonalSphericalFunctionUnramifiedUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.UG (IsUnramInv GU KU Hecke dosetInd)
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists
open Formalism.UG
variable {G : Type} [Group G] {K : Subgroup G}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists
theorem _root_.solution {g g' : G} (h : g' ∈ DoubleCoset.doubleCoset g (K : Set G) K) :
    dosetInd ℂ K g' = dosetInd ℂ K g := by
  rw [dosetInd, dosetInd, DoubleCoset.doubleCoset_eq_of_mem h]
end GlobalTheory.IndefiniteRowSideFullHecke.ZonalExists
