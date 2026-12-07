-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeightUnfold.arg_ne_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:21.934145+00:00
-- url     : https://prove2.me/submissions/4b91127b-0176-4ef1-b11e-b640a7dd73a3

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightUnfold
namespace GlobalTheory.CompanionTheory.HalfWeightUnfold
theorem _root_.solution {p : ℂ} (hp : 0 < p.re) : p.arg ≠ π := by
  intro h
  have := (Complex.arg_eq_pi_iff.1 h).1
  linarith
end GlobalTheory.CompanionTheory.HalfWeightUnfold
