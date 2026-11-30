-- Prove2me | solution 1 for GlobalTheory.exists_poly_limit_of_tendsto_on_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:30:39.709372+00:00
-- url     : https://prove2.me/submissions/013d5ba3-e42a-41b8-a86a-313f89318f02

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_9c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfEvalEqZeroOnOpen
import Theorems.hex_8e.hex_99.Thm_GlobalTheory_exists_weak_limit_of_separating
import Theorems.hex_00.hex_fd.Thm_GlobalTheory_mvPolynomial_eq_zero_of_eval_eq_zero_on_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (d : ℕ) (F : ℝ → MvPolynomial σ ℝ) (U : Set (σ → ℝ)), IsOpen U → U.Nonempty → (∀ R, (F R).totalDegree ≤ d) → (∀ x ∈ U, ∃ L, Filter.Tendsto (fun R => eval x (F R)) Filter.atTop (nhds L)) → ∃ P : MvPolynomial σ ℝ, P.totalDegree ≤ d ∧ (∀ m, Filter.Tendsto (fun R => (F R).coeff m) Filter.atTop (nhds (P.coeff m))) ∧ ∀ x, Filter.Tendsto (fun R => eval x (F R)) Filter.atTop (nhds (eval x P)) := by
  intro σ _ _ d F U hU hne hd hlim
  let V := restrictTotalDegree σ ℝ d
  let ev : (σ → ℝ) → (V →ₗ[ℝ] ℝ) := fun x => (aeval x).toLinearMap ∘ₗ V.subtype
  have hev : ∀ x (z : V), ev x z = eval x (z : MvPolynomial σ ℝ) := fun x z => by
    simp [ev]
  let G : ℝ → V := fun R => ⟨F R, (mem_restrictTotalDegree σ d _).2 (hd R)⟩
  obtain ⟨P, hP⟩ := exists_weak_limit_of_separating (ev '' U) (fun z hz => by
      by_contra h
      push Not at h
      apply hz
      apply Subtype.ext
      refine mvPolynomial_eq_zero_of_eval_eq_zero_on_open hU hne _ fun x hx => ?_
      rw [← hev]
      exact h _ ⟨x, hx, rfl⟩) G (by
      rintro _ ⟨x, hx, rfl⟩
      simpa only [hev] using hlim x hx)
  refine ⟨P, (mem_restrictTotalDegree σ d _).1 P.2, fun m => ?_, fun x => ?_⟩
  · exact hP (lcoeff ℝ m ∘ₗ V.subtype)
  · simpa only [hev] using hP (ev x)
end GlobalTheory
