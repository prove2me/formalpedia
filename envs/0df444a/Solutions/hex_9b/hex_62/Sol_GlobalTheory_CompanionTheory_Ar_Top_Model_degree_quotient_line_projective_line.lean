-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.degree_quotient_line_projective_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:53.715009+00:00
-- url     : https://prove2.me/submissions/cfa01a8c-18a0-4b67-a9d8-4e55982890fa

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Theorems.hex_11.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_degFl_pk_mul
import Theorems.hex_c0.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_degree_tautological_line_projective_line
import Theorems.hex_37.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_degFl_add
import Theorems.hex_8b.hex_20.Thm_Formalism_DegreeFormula_PPowSum_degFl_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.Model
theorem _root_.solution : degFl (X ((), 1) : RP Unit 2) = 1 := by
  have h := degFl_pk_mul (Ψ := Unit) (N := 2) () 1 le_rfl 1
  simp only [pk, Fin.sum_univ_two, pow_one, mul_one] at h
  rw [degFl_add, degree_tautological_line_projective_line] at h
  linarith
end GlobalTheory.CompanionTheory.Ar.Top.Model
