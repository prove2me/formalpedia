-- Prove2me | solution 1 for GlobalTheory.FlagPoly.FunctionalForm.functional_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:13.665244+00:00
-- url     : https://prove2.me/submissions/5c913f70-3d5a-4c30-81ac-c8302f7643fd

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_59.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalLinearRootPowerStatement
import Definitions.hex_f6.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinFormPowEqSumMonomial
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ErrorFunctionalCoefficientBounded
import Theorems.hex_e3.hex_7b.Thm_GlobalTheory_FlagPoly_FunctionalForm_shLin_apply
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_FlagPoly_FunctionalForm_totLin_apply
import Theorems.hex_37.hex_36.Thm_GlobalTheory_FlagPoly_FunctionalForm_ev_invForm
import Theorems.hex_c3.hex_68.Thm_GlobalTheory_FlagPoly_coeff_eq_of_polarisation
import Theorems.hex_60.hex_48.Thm_GlobalTheory_T_shift_functional_linear_root_power


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.FunctionalForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.FunctionalForm
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (j : ℕ) (PP hh : Pol ι N →ₗ[ℝ] ℝ) (vol c : ℝ) (al be : ι → ℝ) (E : Pol ι N), CoefLe E c → (∀ lam, PP (linRoot lam ^ (dimFl ι N + 1)) = vol * (hh (linRoot lam ^ (dimFl ι N + 1)) + ((dimFl ι N : ℝ) + 1) * flagDeg ι N lam * ev lam (invForm j al be)) + ev lam E) → ∃ EE : Pol ι N →ₗ[ℝ] ℝ, (∀ m : (ι × Fin N) →₀ ℕ, m.degree = dimFl ι N + 1 → |EE (monomial m 1)| ≤ c) ∧ ∀ F : Pol ι N, PP F = vol * (hh F - ∑ τ, (al τ - be τ) * shF j τ F - ∑ τ, be τ * totF τ F) + EE F := by
  intro ι _ _ N j PP hh vol c al be E hE h
  let EE : Pol ι N →ₗ[ℝ] ℝ :=
    PP - vol • (hh - ∑ τ, (al τ - be τ) • shLin j τ - ∑ τ, be τ • totLin τ)
  have hEE : ∀ F, EE F =
      PP F - vol * (hh F - ∑ τ, (al τ - be τ) * shF j τ F - ∑ τ, be τ * totF τ F) := by
    intro F
    simp only [EE, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, shLin_apply,
      totLin_apply, smul_eq_mul]
  refine ⟨EE, fun m hm => ?_, fun F => by rw [hEE]; ring⟩
  refine (GlobalTheory.FlagPoly.coeff_eq_of_polarisation ι N (dimFl ι N + 1) EE E (fun lam => ?_) m hm).2.trans (hE m)
  rw [hEE, h, ev_invForm, sub_sub, ← Finset.sum_add_distrib, Finset.mul_sum]
  have : ∀ τ, (al τ - be τ) * shF j τ (linRoot lam ^ (dimFl ι N + 1)) +
      be τ * totF τ (linRoot lam ^ (dimFl ι N + 1)) =
      -(((dimFl ι N : ℝ) + 1) * flagDeg ι N lam * ((al τ - be τ) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j), lam τ i + be τ * ∑ i, lam τ i)) := by
    intro τ
    rw [(GlobalTheory.T.shift_functional_linear_root_power ι N j lam τ).1, (GlobalTheory.T.shift_functional_linear_root_power ι N j lam τ).2]
    ring
  simp only [this, Finset.sum_neg_distrib]
  ring
end GlobalTheory.FlagPoly.FunctionalForm
