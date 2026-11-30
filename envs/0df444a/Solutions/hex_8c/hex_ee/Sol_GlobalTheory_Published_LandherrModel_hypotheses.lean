-- Prove2me | solution 1 for GlobalTheory.Published.LandherrModel.hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:18:02.44553+00:00
-- url     : https://prove2.me/submissions/39276d5f-da6c-45ca-bfb8-88c5a4cc8a75

import Mathlib
import Definitions.hex_45.hex_86.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__AlgebraMapNormOfBasisOneSqrt_07cf76d090f2548e
import Definitions.hex_46.hex_3d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ThreeNeSqAddSq_1d50bb000ba911cd
import Theorems.hex_13.hex_14.Thm_GlobalTheory_Published_LandherrModel_A_herm
import Theorems.hex_44.hex_db.Thm_GlobalTheory_Published_LandherrModel_A_det
import Theorems.hex_34.hex_fa.Thm_GlobalTheory_Published_LandherrModel_A_congr
import Theorems.hex_43.hex_71.Thm_GlobalTheory_Published_Landherr_congr_complex
import Theorems.hex_79.hex_92.Thm_GlobalTheory_Published_Landherr_det_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LandherrModel
namespace GlobalTheory.Published.LandherrModel
theorem _root_.solution :
    (∀ a b, cc ((1 : Matrix (Fin 2) (Fin 2) Qi) a b) = (1 : Matrix (Fin 2) (Fin 2) Qi) b a) ∧
    (∀ a b, cc (A a b) = A b a) ∧ (1 : Matrix (Fin 2) (Fin 2) Qi).det ≠ 0 ∧ A.det ≠ 0 ∧
    (∀ τ : Qi →+* ℂ, ∃ Q : Matrix (Fin 2) (Fin 2) ℂ, Q.det ≠ 0 ∧
      A.map τ = Qᵀ * (1 : Matrix (Fin 2) (Fin 2) Qi).map τ * Q.map conj) ∧
    ∃ x : Qi, (1 : Matrix (Fin 2) (Fin 2) Qi).det / A.det = x * cc x := by
  refine ⟨?_, A_herm, by simp, by rw [A_det]; norm_num, Landherr.congr_complex A_congr,
    Landherr.det_norm (by simp) A_congr⟩
  intro a b
  fin_cases a <;> fin_cases b <;> simp [cc]
end GlobalTheory.Published.LandherrModel
