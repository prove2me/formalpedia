-- Prove2me | solution 3 for GlobalTheory.PointFormSign.DomCurv.domGram_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:24.295329+00:00
-- url     : https://prove2.me/submissions/61cf5f8d-a14f-471a-b1b9-54d1e851427d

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold domGram; try unfold domForm; first | rfl | omega | ring | norm_num | simp_all | grind)
