-- Prove2me | solution 1 for GlobalTheory.InterpDiff.form_conn_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:23.178342+00:00
-- url     : https://prove2.me/submissions/43ee1e55-96bc-4aa4-8c90-2817b48fc56d

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.InterpDiff
namespace GlobalTheory.InterpDiff
theorem _root_.solution {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
    {K : (ι → ℂ) → Matrix n n ℂ} {z : ι → ℂ} (hu : IsUnit (K z).det) (ξ : ι → ℂ) (v w : n → ℂ) :
    form (K z) (conn K z ξ *ᵥ v) w = form (mdel K z ξ) v w := by
  rw [← conn_transpose_mul hu, form, form, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]
end GlobalTheory.InterpDiff
