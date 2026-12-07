-- Prove2me | solution 1 for GlobalTheory.CtCont.continuous_ctf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:07.779802+00:00
-- url     : https://prove2.me/submissions/e523024e-5740-41e4-a5ea-9e0793b31550

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCocompactInArithmeticStatement
import Definitions.hex_c4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBound
import Theorems.hex_fe.hex_13.Thm_GlobalTheory_CtCont_continuous_setIntegral_of_cocompact
import Theorems.hex_fe.hex_39.Thm_GlobalTheory_CtCont_topGroup_secondCountable
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b0.hex_ed.Thm_GlobalTheory_T_unipotent_cocompact_in_arithmetic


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
noncomputable section
open GlobalTheory GlobalTheory.CtCont
namespace GlobalTheory.CtCont
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ → ∀ f : UA σ G.W.J → ℂ, Continuous f → (∀ γ ∈ ratU σ G.W.J, ∀ h, f (γ * h) = f h) → ∀ (μ : Measure (unip σ G.W H')) (𝓕 : Set (unip σ G.W H')), μ.IsHaarMeasure → IsFundamentalDomain ((ratU σ G.W.J).subgroupOf (unip σ G.W H')) 𝓕 μ → μ 𝓕 = 1 → Continuous (GlobalTheory.CtTyp.ctf H' μ 𝓕 f) := by
  intro F E _ _ _ _ _ σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA f hf hinv μ 𝓕 _ _ h1
  obtain ⟨i1, i2⟩ := topGroup_secondCountable σ G.W.J
  haveI : BorelSpace (UA σ G.W.J) := ⟨rfl⟩
  haveI : FirstCountableTopology (UA σ G.W.J) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ i2
  haveI : ContinuousMul (UA σ G.W.J) := i1.toContinuousMul
  exact continuous_setIntegral_of_cocompact (ratU σ G.W.J) (unip σ G.W H')
    (GlobalTheory.T.unipotent_cocompact_in_arithmetic F E σ B a a' G X om om' hT d₁ W₁ H' i₀ i₁ hA) f hf hinv μ 𝓕 (by rw [h1]; exact ENNReal.one_ne_top)
end GlobalTheory.CtCont
