-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.stdBasis_repr_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:43:13.545217+00:00
-- url     : https://prove2.me/submissions/9e9575db-7516-4ddf-8f3e-0fb3a41611d5

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
theorem solution {g : ℕ} (z : Fin g → ℂ) (j : Fin g) :
    (stdBasis g).repr z ⟨j, 1⟩ = (z j).im := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold stdBasis; try unfold repr; first | rfl | simp_all | ring | omega | grind | aesop)
