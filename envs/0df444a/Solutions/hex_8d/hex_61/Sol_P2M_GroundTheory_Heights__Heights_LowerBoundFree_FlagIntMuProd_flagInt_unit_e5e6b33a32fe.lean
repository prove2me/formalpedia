-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_unit_e5e6b33a32fe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:57:07.311135+00:00
-- url     : https://prove2.me/submissions/4f3a1531-08d9-480d-97ce-9aacbc744d47

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Definitions.hex_c1.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd
import Theorems.hex_10.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_muPoly_eq_sum_b1bca639cafd
import Theorems.hex_ca.hex_db.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_monomial_rhoBlock_3ea5363fa9ce
import Theorems.hex_bb.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_flagInt_prod_21410ecd8ff0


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
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
theorem _root_.solution {k : ℕ} :
    flagInt Unit N (muPoly Unit N j ^ k * monomial (rhoBlock Unit N j) 1) =
      flagIntOne N (muOne N j ^ k * monomial (rhoBlockOne N j) 1) := by
  rw [muPoly_eq_sum, monomial_rhoBlock, Fintype.sum_unique, Fintype.prod_unique, ← map_pow, ← map_mul,
    ← Fintype.prod_unique (fun τ : Unit => rename (sliceEmb τ) (muOne N j ^ k * monomial (rhoBlockOne N j) 1)),
    flagInt_prod, Fintype.prod_unique]
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
