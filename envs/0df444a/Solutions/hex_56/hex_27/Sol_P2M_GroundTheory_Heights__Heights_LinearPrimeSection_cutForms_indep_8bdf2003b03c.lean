-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_cutForms_indep_8bdf2003b03c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:46:22.079223+00:00
-- url     : https://prove2.me/submissions/bba9017c-5c83-48fa-89b8-8a9c7045d4e1

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
omit [Fintype T]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {n : ℕ} (M : T → Fin (n + 2) → k) (hM : LinFormsIndep M) (c : T) (j₀ : Fin (n + 2)) :
    LinFormsIndep (cutForms M c j₀) := by
  intro w hw
  set v : Fin (n + 2) → k := Fin.insertNth j₀ (-∑ j', M c (j₀.succAbove j') / M c j₀ * w j') w with hv
  have hv0 : v = 0 := by
    apply hM
    intro t
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [hv, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    have := hw t
    simp only [cutForms] at this
    rw [← this]
    simp only [sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.mul_sum, mul_assoc]
    ring
  funext j'
  have := congrFun hv0 (j₀.succAbove j')
  simpa [hv] using this
end GroundTheory.Heights₂.Heights.LinearPrimeSection
