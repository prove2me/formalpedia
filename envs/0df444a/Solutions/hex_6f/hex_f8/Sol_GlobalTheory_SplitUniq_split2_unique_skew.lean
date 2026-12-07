-- Prove2me | solution 1 for GlobalTheory.SplitUniq.split2_unique_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:58:08.870054+00:00
-- url     : https://prove2.me/submissions/32fb6fc8-0719-4261-99d6-2760a6d24b91

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_03.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentHaarDomainStatement
import Definitions.hex_ed.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFunctionsAdaptedPlane
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_SplitUniq_split2_eq
import Theorems.hex_61.hex_cd.Thm_GlobalTheory_SplitUniq_exists_levi_skew
import Theorems.hex_0b.hex_2b.Thm_GlobalTheory_T_exists_unipotent_haar_domain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SplitUniq
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open Matrix GlobalTheory.LeviLine
namespace GlobalTheory.SplitUniq
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (W : Spc F E (a + a')) (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ r s r₁ s₁ : ℕ) (X : Chars F E), B.IsGood σ → a' < a → W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ f fa fb fa' fb' : UA σ W.J → ℂ, Split2 W₁ H' X f fa fb → Split2 W₁ H' X f fa' fb' → fa = fa' ∧ fb = fb' := by
  intro _ F E _ _ _ _ _ σ B a a' W d₁ W₁ H' i₀ i₁ r s r₁ s₁ X hB hlt hW hW₁ hH f fa fb fa' fb' h₁ h₂
  exact split2_eq hlt (GlobalTheory.T.exists_unipotent_haar_domain F E σ B (a + a') d₁ W W₁ H' i₀ i₁ r s r₁ s₁ hB hW hW₁ hH) (exists_levi_skew hB hW hH) h₁ h₂
end GlobalTheory.SplitUniq
