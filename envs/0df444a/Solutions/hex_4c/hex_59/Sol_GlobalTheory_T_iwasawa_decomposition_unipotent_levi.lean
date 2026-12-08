-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_decomposition_unipotent_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:40:44.536129+00:00
-- url     : https://prove2.me/submissions/b9c748a3-4dfa-4875-9f7c-a7d1cfd3fa5f

import Mathlib
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLevi
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_fa.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionUnipotentLeviStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_8d.hex_55.Thm_Formalism_L2_Pj_iwasawa
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_70.hex_1c.Thm_GlobalTheory_RealIwasawa_iwasawa
import Theorems.hex_e1.hex_68.Thm_GlobalTheory_ThK_IwasawaLine_iwasawa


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ →
    ∀ g : UA σ G.W.J, ∃ n ∈ unip σ G.W H', ∃ (t : (AE F E)ˣ) (m₁ : UA σ G.W.J), IsLevi (W₁ := W₁) H' t 1 m₁ ∧
      ∃ (h₁ : UA σ W₁.J) (m₂ : UA σ G.W.J), IsLevi (W₁ := W₁) H' 1 h₁ m₂ ∧ ∃ k ∈ finK σ G.W B.emb, g = n * m₁ * m₂ * k := by
  first | exact @GlobalTheory.ThK.IwasawaLine.iwasawa | exact GlobalTheory.ThK.IwasawaLine.iwasawa | (intros; apply GlobalTheory.ThK.IwasawaLine.iwasawa <;> assumption)
end _root_.GlobalTheory.T
