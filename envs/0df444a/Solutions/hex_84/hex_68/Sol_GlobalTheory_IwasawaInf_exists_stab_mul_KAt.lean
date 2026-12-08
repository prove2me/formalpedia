-- Prove2me | solution 1 for GlobalTheory.IwasawaInf.exists_stab_mul_KAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:40:27.898706+00:00
-- url     : https://prove2.me/submissions/b23db2cc-7922-4558-aff0-67d0fedbbc94

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_8b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLineStab
import Definitions.hex_a0.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousFunctionStabilizerIntegral
import Definitions.hex_ec.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLineStabilizerDecomposition
import Theorems.hex_8d.hex_55.Thm_Formalism_L2_Pj_iwasawa
import Theorems.hex_20.hex_3e.Thm_GlobalTheory_IwLine_iwasawa
import Theorems.hex_d3.hex_17.Thm_GlobalTheory_KAvg_prH_mem
import Theorems.hex_00.hex_ee.Thm_GlobalTheory_KAvg_prH_mem_KAt
import Theorems.hex_d6.hex_88.Thm_GlobalTheory_KAvg_prH_mulVec
import Theorems.hex_78.hex_cc.Thm_GlobalTheory_KAvg_prH_of_mem
import Theorems.hex_70.hex_1c.Thm_GlobalTheory_RealIwasawa_iwasawa
import Theorems.hex_cc.hex_9f.Thm_GlobalTheory_ValIwasawa_iwasawa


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.IwasawaKAvgInt
open GlobalTheory GlobalTheory.IwasawaInf
namespace GlobalTheory.IwasawaInf
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n₁ : ℕ) (X : Spc F E (n₁ + 2)) (X₁ : Spc F E n₁) (H : Plane E (n₁ + 2) n₁) (i₀ i₁ r s : ℕ),
    B.IsGood σ → X.IsHerm σ B r s → H.IsAdapted σ B X X₁ i₀ i₁ → ∀ K : Subgroup (UA σ X.J), IsStab B K →
    ∀ g ∈ UAt σ X (evI F), ∃ p ∈ UAt σ X (evI F), (∃ t : (AE F E)ˣ, mat p *ᵥ incV F H.x = t.1 • incV F H.x) ∧
      ∃ k ∈ KAt K (evI F), g = p * k := by
  intro F E _ _ _ _ _ σ B b X X₁ H i₀ i₁ r s hB hX hH K hK g hg
  obtain ⟨p, ⟨l, hl⟩, k, hk, e⟩ := GlobalTheory.IwLine.iwasawa B hB hX hH g
  refine ⟨GlobalTheory.KAvg.prH σ X.J (GlobalTheory.KAvg.idem_realAd F) p, GlobalTheory.KAvg.prH_mem p,
    ⟨_, GlobalTheory.KAvg.prH_mulVec _ hl⟩, GlobalTheory.KAvg.prH σ X.J (GlobalTheory.KAvg.idem_realAd F) k,
    GlobalTheory.KAvg.prH_mem_KAt hK ((hK k).2 hk), ?_⟩
  rw [← map_mul, ← e, GlobalTheory.KAvg.prH_of_mem hg]
end GlobalTheory.IwasawaInf
