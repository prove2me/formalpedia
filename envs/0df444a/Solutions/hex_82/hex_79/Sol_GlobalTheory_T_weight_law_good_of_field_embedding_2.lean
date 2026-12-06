-- Prove2me | solution 2 for GlobalTheory.T.weight_law_good_of_field_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:34.850382+00:00
-- url     : https://prove2.me/submissions/60414b70-186d-4786-a741-6a26374665b8

import Mathlib
import Definitions.hex_9e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbedding
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_30.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightLawGoodOfFieldEmbeddingStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_33.hex_13.Thm_GlobalTheory_Mem_LatGood_lawGood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ} (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n), FOk emb σ → S.Ok → ∀ h, S.LawGood emb lam h := by
  first | exact @GlobalTheory.Mem.LatGood.lawGood | exact GlobalTheory.Mem.LatGood.lawGood | (intros; apply GlobalTheory.Mem.LatGood.lawGood <;> assumption)
end _root_.GlobalTheory.T
