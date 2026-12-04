-- Prove2me | solution 2 for PositivityTheory.ThKEnd.Two.Semi.p_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:38:02.960479+00:00
-- url     : https://prove2.me/submissions/e6f44e09-f2e2-4c36-b5f7-8b9c25b02bc5

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {S A B : Type} [Group S] [Group A] [Group B] [TopologicalSpace S] [TopologicalSpace A] [TopologicalSpace B]
  {Γ : Subgroup S} {ΓA : Subgroup A} {ΓB : Subgroup B} {j : A →* S} {ι : B →* S} {p : S → A} {π : S →* B}
namespace PositivityTheory.ThKEnd.Two
namespace Semi
theorem _root_.solution (h : Semi Γ ΓA ΓB j ι p π) (a : A) (s : S) : p (j a * s) = a * p s := by
  have := h.dec (j a * s)
  rw [map_mul, h.πj, one_mul] at this
  refine h.inj (mul_right_cancel (b := ι (π s)) ?_)
  rw [this, map_mul, mul_assoc, h.dec]
end Semi
end PositivityTheory.ThKEnd.Two
