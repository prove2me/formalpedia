-- Prove2me | solution 1 for GlobalTheory.IndJacBlock.Bwd.leviProj_eq_of_lastRows_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:38.899504+00:00
-- url     : https://prove2.me/submissions/2710cc75-e973-44b3-b7cc-229f0a126775

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
import Theorems.hex_c5.hex_7f.Thm_GlobalTheory_IndJacBlock_Bwd_pairPlace_val_one
import Theorems.hex_48.hex_1f.Thm_GlobalTheory_IndJacBlock_Bwd_lastRows_mul_apply
import Theorems.hex_36.hex_c0.Thm_GlobalTheory_IndJacBlock_Bwd_mul_lastCols_apply_last
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_IndJacBlock_block_size_pair_sum
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock GlobalTheory.IndJacBlock.Bwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndJacBlock.Bwd
theorem _root_.solution {n d : ℕ} (hnd : n ≤ d) (b : parab k (pairPlace (b2 n d) (block_size_pair_sum hnd)))
    {D : GL (Fin n) k} (hD : FullRankCoinv.Y0 k n d * (b : GL (Fin d) k).1 = D.1 * FullRankCoinv.Y0 k n d) :
    (show GL (Fin n) k from leviProj k _ b 1) = D := by
  ext i j
  have h := congrFun (congrFun hD i) ⟨d - n + j, by omega⟩
  rw [lastRows_mul_apply hnd, mul_lastCols_apply_last hnd] at h
  rw [← h]
  refine (leviProj_apply k _ b 1 i j).trans ?_
  exact congrArg₂ (b : GL (Fin d) k).1 (Fin.ext (pairPlace_val_one (b2 n d) (block_size_pair_sum hnd) i))
    (Fin.ext (pairPlace_val_one (b2 n d) (block_size_pair_sum hnd) j))
end GlobalTheory.IndJacBlock.Bwd
