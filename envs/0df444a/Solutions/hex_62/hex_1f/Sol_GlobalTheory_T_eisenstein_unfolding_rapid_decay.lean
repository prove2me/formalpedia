-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_unfolding_rapid_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:12:36.96538+00:00
-- url     : https://prove2.me/submissions/ff6dffd2-3ed0-44a9-a8a5-ae4564809b27

import Mathlib
import Definitions.hex_f9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinUnfoldingRapidDecay
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_73.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinUnfoldingRapidDecayStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_4d.hex_2f.Thm_GlobalTheory_CuspCont_isCT_integral_of_regFam
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {d d₁ : ℕ}
    (W : Spc F E d) (H' : Plane E d d₁) (μ : Measure (UA σ W.J)), μ.IsHaarMeasure →
    ∀ (𝓕 : Set (UA σ W.J)) (f : UA σ W.J → ℂ) (Ez : ℂ → UA σ W.J → UA σ W.J → ℂ) (s₀ : ℂ) (R₀ : ℝ), Continuous f →
      (∀ N : ℕ, IntegrableOn (fun h => ‖f h‖ * (qht h : ℝ) ^ N) 𝓕 μ) →
      (∀ h, ∃ C : ℝ, ∀ u ∈ unip σ W H', (qht (u * h) : ℝ) ≤ C) →
      GlobalTheory.CuspDbl.IsRegFam (fun h : UA σ W.J => (qht h : ℝ)) s₀ Ez →
      (∀ s : ℂ, R₀ < s.re → IsCT H' (fun h => ∫ h' in 𝓕, f h' * Ez s h h' ∂μ) 0) →
      IsCT H' (fun h => ∫ h' in 𝓕, f h' * Ez s₀ h h' ∂μ) 0 := by
  first | exact @GlobalTheory.CuspCont.isCT_integral_of_regFam | exact GlobalTheory.CuspCont.isCT_integral_of_regFam | (intros; apply GlobalTheory.CuspCont.isCT_integral_of_regFam <;> assumption)
end _root_.GlobalTheory.T
