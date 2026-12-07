-- Prove2me | solution 2 for GlobalTheory.TilClass.two_pow_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:06.977416+00:00
-- url     : https://prove2.me/submissions/18f72a06-992f-4a77-acb7-c914bcd257f7

import Mathlib
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CongruenceLevelEqDepthSucc
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StatementWithTransposeOfBranching
import Definitions.hex_90.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeDiamondPreservesComplexForms
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_30.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TilLatticesOfLevel
import Theorems.hex_18.hex_ed.Thm_GlobalTheory_TilClass_four_lt_level_prime
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_b1.hex_0d.Thm_Formalism_L2_Col_Fields_Ok_rankQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TilClass
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.TopStep (sumE prH extI redGL)
variable {X : Fields} {Pr : Primes X}
namespace GlobalTheory.TilClass
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) :
    2 ^ Module.finrank ℚ X.E < ∏ P ∈ Pr.vT u, Ideal.absNorm P.asIdeal := by
  have hf : X.f ≠ 0 := by
    rw [Fields.f, hX.card_Tau]
    exact (Module.finrank_pos).ne'
  rw [hX.rankQ, Finset.prod_congr rfl fun Q hQ => hPr.vT_norm u Q hQ, Finset.prod_const, hPr.vT_card, pow_mul]
  exact Nat.pow_lt_pow_left (four_lt_level_prime hPr u) hf
end GlobalTheory.TilClass
