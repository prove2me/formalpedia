-- Prove2me | solution 2 for GlobalTheory.PointFormSign.DomCurv.domGram_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:19.400706+00:00
-- url     : https://prove2.me/submissions/7a970f29-6a37-4b75-8247-02827a153303

import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
import Definitions.hex_c1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureBoundedDomainHodgeG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointFormSign GlobalTheory.PointFormSign.DomCurv
variable {m r : ℕ}
theorem solution (x : Fin m → Fin r → ℂ) : domGram m r x = ((domForm m r x)⁻¹)ᵀ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
