-- Prove2me | solution 2 for GlobalTheory.MaxCusp.mat_Zb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:20:02.199321+00:00
-- url     : https://prove2.me/submissions/ed4a71b2-ff17-4cf5-95ec-9fedd7001bb2

import Mathlib
import Definitions.hex_0f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientSupportHolds
import Definitions.hex_45.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FixedPointImaginarySpan
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Theorems.hex_ea.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_mat_Zb
import Theorems.hex_3b.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientMatrices_mat_Zb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
theorem solution (u : Fin d → Fin r → E) (b : X.Ψ → Fin d → Fin d → ℂ) (x : Frame X.Ψ r) (τ : X.Ψ) :
    mat (Zb X u b x) τ = zmat X u b τ * mat x τ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
