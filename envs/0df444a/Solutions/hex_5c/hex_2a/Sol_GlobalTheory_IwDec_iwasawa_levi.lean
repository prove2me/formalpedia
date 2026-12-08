-- Prove2me | solution 1 for GlobalTheory.IwDec.iwasawa_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:39:42.629561+00:00
-- url     : https://prove2.me/submissions/8e8d0c08-1706-461e-8bdb-7c85bf77aaf2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_94.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingMultiplicativeStatement
import Definitions.hex_5e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLeviCompatible
import Theorems.hex_8d.hex_55.Thm_Formalism_L2_Pj_iwasawa
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_20.hex_3e.Thm_GlobalTheory_IwLine_iwasawa
import Theorems.hex_70.hex_1c.Thm_GlobalTheory_RealIwasawa_iwasawa
import Theorems.hex_4e.hex_b2.Thm_GlobalTheory_StabHaar_isStab_stabK
import Theorems.hex_94.hex_b9.Thm_GlobalTheory_T_levi_embedding_multiplicative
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.IwDec
namespace GlobalTheory.IwDec
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → B.IsGood σ → G.IsGood B → G₁.IsGood B →
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K → ∀ m : (AE F E)ˣ → UA σ G₁.V.J → UA σ G.V.J, (∀ l g₀, IsLevi H l g₀ (m l g₀)) →
    ∀ g : UA σ G.V.J, ∃ n ∈ unip σ G.V H, ∃ l g₀, ∃ k ∈ K, g = n * m l g₀ * k := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' hC hB hG hG₁ K hK m hm g
  obtain ⟨p, hp, k, hk, rfl⟩ := GlobalTheory.IwLine.iwasawa B hB hG.hV hC.hH g
  have hkK : k ∈ K := (hK k).2 ((GlobalTheory.StabHaar.isStab_stabK (σ := σ) B G.V k).1 hk)
  obtain ⟨⟨n, l, g₀⟩, hz, -⟩ :=
    (GlobalTheory.T.levi_embedding_multiplicative F E σ B (b + 2) b G.V G₁.V _ _ _ _ 0 (b + 1) H hB hG.hV hG₁.hV hC.hH m hm).2.2.2.1 p hp
  exact ⟨n.1, n.2, l, g₀, k, hkK, by rw [hz]⟩
end GlobalTheory.IwDec
