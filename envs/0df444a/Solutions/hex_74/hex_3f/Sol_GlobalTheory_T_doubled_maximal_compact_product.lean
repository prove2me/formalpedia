-- Prove2me | solution 1 for GlobalTheory.T.doubled_maximal_compact_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:35:03.781647+00:00
-- url     : https://prove2.me/submissions/baebfb09-4552-48b6-b1a8-b3c88177aaf1

import Mathlib
import Definitions.hex_7b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactDoublingProductDecomp
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_7b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactDoublingProductDecompStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5e.hex_f9.Thm_GlobalTheory_DefDblCompact_exists_blocks_of_kInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' → min r s' = 0 →
    ∀ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ →
    ∀ k ∈ KInf σ X₂ B.emb, ∃ k₁ ∈ KInf σ X B.emb, ∃ k₂ ∈ KInf σ X B.emb, k = i (k₁, k₂) := by
  first | exact @GlobalTheory.DefDblCompact.exists_blocks_of_kInf | exact GlobalTheory.DefDblCompact.exists_blocks_of_kInf | (intros; apply GlobalTheory.DefDblCompact.exists_blocks_of_kInf <;> assumption)
end _root_.GlobalTheory.T
