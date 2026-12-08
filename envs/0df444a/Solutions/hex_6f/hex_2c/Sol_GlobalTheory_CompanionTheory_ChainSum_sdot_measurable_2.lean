-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.ChainSum.sdot_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:49.773661+00:00
-- url     : https://prove2.me/submissions/8007ef46-518a-4457-9852-b0a935aa3bb0

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_e3.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainSum
theorem solution {m : ℕ} (e : Fin m → SignType) : Measurable (sdot e) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sdot; first | fun_prop | continuity | measurability | simp_all | aesop)
