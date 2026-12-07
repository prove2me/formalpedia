-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaBound.dom_neg_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:11:36.116868+00:00
-- url     : https://prove2.me/submissions/b2a34016-30ba-4294-8726-4ea782446694

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaBound
namespace GlobalTheory.CompanionTheory.ThetaBound
theorem _root_.solution (ν : ℕ) (y : ℝ) (i : ℕ) :
    dom ν y (-((i : ℤ) + 1)) = y ^ (-(ν : ℝ) / 2) * Real.exp (-(π * y) * ((i : ℝ) + 1) ^ 2) := by
  have h : -((i : ℤ) + 1) ≠ 0 := by omega
  rw [dom, if_neg h]
  push_cast
  rw [neg_sq]
end GlobalTheory.CompanionTheory.ThetaBound
