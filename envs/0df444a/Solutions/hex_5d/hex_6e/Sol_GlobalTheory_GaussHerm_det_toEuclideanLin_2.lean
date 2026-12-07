-- Prove2me | solution 2 for GlobalTheory.GaussHerm.det_toEuclideanLin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:59.109097+00:00
-- url     : https://prove2.me/submissions/a9cce843-0743-4268-8954-fac771c0ab53

import Mathlib
import Definitions.hex_f5.hex_ca.Def_ReciprocityTheory_L2DbarEstimates_IsLocalHomeomorph
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralExpNegHermitianFormPosDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Metric ReciprocityTheory.L2DbarEstimates
open scoped ComplexOrder
open GlobalTheory GlobalTheory.GaussHerm
theorem solution {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.det (Matrix.toEuclideanLin C) = C.det := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
