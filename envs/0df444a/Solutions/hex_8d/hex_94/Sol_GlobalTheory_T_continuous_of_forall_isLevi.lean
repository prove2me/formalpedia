-- Prove2me | solution 1 for GlobalTheory.T.continuous_of_forall_isLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:35:29.683118+00:00
-- url     : https://prove2.me/submissions/1e1d05bd-6020-46fa-afc4-6cb96ff81c14

import Mathlib
import Definitions.hex_db.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLevi
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c8.hex_31.Thm_GlobalTheory_LeviCont_continuous_levi
import Theorems.hex_fc.hex_40.Thm_GlobalTheory_MixModel_HypDec_continuous_levi
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r' s' r₁ s₁ : ℕ), W.IsSkew σ B r' s' → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ f : UA σ W₁.J → UA σ W.J, (∀ h₁, IsLevi H' 1 h₁ (f h₁)) → Continuous f := by
  first | exact @GlobalTheory.LeviCont.continuous_levi | exact GlobalTheory.LeviCont.continuous_levi | (intros; apply GlobalTheory.LeviCont.continuous_levi <;> assumption)
end _root_.GlobalTheory.T
