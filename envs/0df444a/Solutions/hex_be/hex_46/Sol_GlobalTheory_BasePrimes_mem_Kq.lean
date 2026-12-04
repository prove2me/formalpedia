-- Prove2me | solution 1 for GlobalTheory.BasePrimes.mem_Kq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:27:54.887768+00:00
-- url     : https://prove2.me/submissions/16a804ad-81c7-4d3e-be0c-74ce59184fb7

import Mathlib
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Theorems.hex_77.hex_27.Thm_Formalism_MainNotions_UnusedSlot33_HK_sigmaOf_fix_K
import Theorems.hex_a1.hex_41.Thm_GlobalTheory_Mem_Base_fields_emb_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open Formalism.L2.Col
open GlobalTheory GlobalTheory.BasePrimes
namespace GlobalTheory.BasePrimes
theorem _root_.solution (B : Base) {x : B.host.E} (hx : x ∈ B.host.K) : x ∈ B.fields.Kq := by
  intro τ τ'
  rw [B.fields_emb_apply, B.fields_emb_apply, Formalism.MainNotions.UnusedSlot33.HK.sigmaOf_fix_K B.host _ τ.2 x hx,
    Formalism.MainNotions.UnusedSlot33.HK.sigmaOf_fix_K B.host _ τ'.2 x hx]
end GlobalTheory.BasePrimes
