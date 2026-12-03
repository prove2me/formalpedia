-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_norm_ev_smul_80337ef58d9e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:43:41.974797+00:00
-- url     : https://prove2.me/submissions/c55def06-79d7-43c7-8f6f-27f207573237

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Theorems.hex_3c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eval_smul_of_isMultiHomog_286e37c94818

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution {F : MRing ι} {a : K → ℕ} (hF : IsMultiHomog F a) (c : K → ℂ) (x : (Σ k, ι k) → ℂ) :
    ‖ev F (fun p => c p.1 * x p)‖ ^ 2 = (∏ k, ‖c k‖ ^ (2 * a k)) * ‖ev F x‖ ^ 2 := by
  rw [ev, eval_smul_of_isMultiHomog hF, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
