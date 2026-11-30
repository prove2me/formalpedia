-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_prod_21410ecd8ff0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:27:45.791188+00:00
-- url     : https://prove2.me/submissions/f0b5ea3f-0df0-416b-8d89-dd57a665a54f

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Theorems.hex_4d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_coeff_glue_prod_cdf6ba7c4bd0
import Theorems.hex_33.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_rhoMono_eq_glue_258e0016a938
import Theorems.hex_17.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_rename_weylAct_sliceEmb_291d580d68d3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
theorem _root_.solution (q : Ψ → MvPolynomial (Fin N) ℚ) :
    flagInt Ψ N (∏ τ, rename (sliceEmb τ) (q τ)) = ∏ τ, flagIntOne N (q τ) := by
  unfold flagInt antisym flagIntOne
  rw [coeff_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_smul, map_prod, rhoMono_eq_glue]
  simp_rw [rename_weylAct_sliceEmb]
  rw [coeff_glue_prod, weylSign, smul_eq_mul, ← Finset.prod_mul_distrib]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
