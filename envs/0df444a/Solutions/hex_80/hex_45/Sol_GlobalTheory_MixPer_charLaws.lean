-- Prove2me | solution 1 for GlobalTheory.MixPer.charLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:01:09.575215+00:00
-- url     : https://prove2.me/submissions/7e530a4a-c479-482a-9b20-7472936dac63

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_CharLaws_continuous_psiBes
import Theorems.hex_fb.hex_b2.Thm_GlobalTheory_CharLaws_psiBes_rat
import Theorems.hex_5c.hex_0a.Thm_GlobalTheory_CharLaws_psiBes_conj
import Theorems.hex_59.hex_d9.Thm_GlobalTheory_CharLaws_psiFlag_conj
import Theorems.hex_62.hex_13.Thm_GlobalTheory_CharLaws_mem_besGrp
import Theorems.hex_0c.hex_22.Thm_GlobalTheory_CharLaws_embRel_embA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer
namespace GlobalTheory.MixPer
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ), IsCharAF D.host.F ψ → ∀ (S S₀ A L : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (o : OrthDec S₀ A L) (ζ : Fin L.rank → D.host.E) (θ : D.host.E), (∀ z, Continuous (psiBes ψ d θ z)) ∧ (∀ z, ∀ γ ∈ GQ S, psiBes ψ d θ z γ = 1) ∧ (∀ n h, psiBes ψ d θ (vecB o ζ) (embA d o h * n * (embA d o h)⁻¹) = psiBes ψ d θ (vecB o ζ) n) ∧ (∀ n h, psiFlag ψ d (d.emb0 h * n * (d.emb0 h)⁻¹) = psiFlag ψ d n) ∧ (∀ g, g ∈ besGrp d o ↔ ∃ n ∈ flagN d, ∃ h, g = n * embA d o h) ∧ ∀ ι : A.V →ₗ[D.host.E] S.V, frameMat S A ι = d.i₀ * o.iA → ∀ h, EmbRel S A ι (embA d o h) h := by
  intro D ψ hψ S S₀ A L ρ d o ζ θ
  exact ⟨fun z => GlobalTheory.CharLaws.continuous_psiBes ψ d hψ.1 θ z,
    fun z γ hγ => GlobalTheory.CharLaws.psiBes_rat ψ d hψ.2.2.1 θ z hγ,
    fun n h => GlobalTheory.CharLaws.psiBes_conj ψ d o θ ζ n h,
    fun n h => GlobalTheory.CharLaws.psiFlag_conj ψ d n h,
    fun g => GlobalTheory.CharLaws.mem_besGrp d o g,
    fun ι hι h => GlobalTheory.CharLaws.embRel_embA d o ι hι h⟩
end GlobalTheory.MixPer
