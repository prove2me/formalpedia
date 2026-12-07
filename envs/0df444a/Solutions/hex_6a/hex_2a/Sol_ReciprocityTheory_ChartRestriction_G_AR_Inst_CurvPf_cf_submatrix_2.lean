-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf.cf_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:16:34.494488+00:00
-- url     : https://prove2.me/submissions/05ca2fbf-cbbe-470c-8d1c-19efd6a4d6b6

import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_56.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_CoeffMatrixZeroCorrectedLineGramPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
open Polynomial Matrix ReciprocityTheory.AnForm.P
variable {r m : ℕ} (hm : m ≤ r) (D : Fin r → ℝ) (Y : Matrix (Fin r) (Fin r) ℂ)
theorem solution {α β γ δ : Type*} (k : ℕ) (P : Matrix α β ℂ[X]) (f : γ → α) (g : δ → β) :
    cf k (P.submatrix f g) = (cf k P).submatrix f g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
