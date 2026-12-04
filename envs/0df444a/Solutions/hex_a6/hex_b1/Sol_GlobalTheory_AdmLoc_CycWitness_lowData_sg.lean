-- Prove2me | solution 1 for GlobalTheory.AdmLoc.CycWitness.lowData_sg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:23.002245+00:00
-- url     : https://prove2.me/submissions/6d2c3713-45f9-44e9-881a-4ddf657a9146

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_87.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCycOInvPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdmLoc GlobalTheory.AdmLoc.CycWitness
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Module TensorProduct
namespace GlobalTheory.AdmLoc.CycWitness
theorem _root_.solution {t : ℕ} (h1 : 1 ≤ t) (h4 : t ≤ 4) {l : ℕ} (hl : 17 ≤ l) (i : ZMod 1) :
    (lowData t h1 h4).sg l i = 0 := by
  have hl' : (17 : ℝ) ≤ l := by exact_mod_cast hl
  have hi : (l : ℝ)⁻¹ ≤ 17⁻¹ := inv_anti₀ (by norm_num) hl'
  have h0 : (0 : ℝ) ≤ (l : ℝ)⁻¹ := by positivity
  have h : ∀ j : ℕ, ((12 : ℕ) : ℝ) / (l : ℝ) ^ (j + 1) = (12 * (l : ℝ)⁻¹) * ((l : ℝ)⁻¹) ^ j := by
    intro j; push_cast; rw [div_eq_mul_inv, ← inv_pow]; ring
  change ⌊∑' j : ℕ, ((12 : ℕ) : ℝ) / (l : ℝ) ^ (j + 1)⌋₊ = 0
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 (by linarith), Nat.floor_eq_zero,
    mul_inv_lt_iff₀ (by linarith)]
  linarith
end GlobalTheory.AdmLoc.CycWitness
