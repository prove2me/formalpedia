-- Prove2me | solution 1 for GlobalTheory.meanLog_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:50:28.65893+00:00
-- url     : https://prove2.me/submissions/4f12aa52-1fe9-4f4d-a43b-8de76a3deb1b

import Mathlib
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_56.hex_01.Def_ReciprocityTheory_SemistableReduction_SemiDegCA
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_af.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_TraceFormDualOneTraceFormDual
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_e1.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OneMulConjFracOneEqInvDifferent
import Theorems.hex_57.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_FreeQuotientRank_sum_embeddings_restrict
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped nonZeroDivisors ComplexOrder
open GlobalTheory
variable {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
namespace GlobalTheory
theorem _root_.solution (j : E →+* L) (n : (E →+* ℂ) → ℝ) : meanLog L (fun s => n (s.comp j)) = meanLog E n := by
  let _ := j.toAlgebra
  have h1 : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  have h2 : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have h := ReciprocityTheory.ChartRestriction.G.FreeQuotientRank.sum_embeddings_restrict (K₁ := L) fun s => Real.log (n s)
  rw [meanLog, meanLog, ← finrank_mul_finrank ℚ E L, Nat.cast_mul, div_eq_iff (by positivity)]
  refine h.trans ?_
  field_simp
end GlobalTheory
