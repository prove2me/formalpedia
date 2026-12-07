-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.stdBasis_repr_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:02:45.728433+00:00
-- url     : https://prove2.me/submissions/2c1fce66-66bf-4e63-ae08-3c0eda1391f8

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
