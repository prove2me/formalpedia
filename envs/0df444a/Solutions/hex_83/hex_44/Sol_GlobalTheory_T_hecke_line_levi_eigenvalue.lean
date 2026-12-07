-- Prove2me | solution 1 for GlobalTheory.T.hecke_line_levi_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:05:37.975556+00:00
-- url     : https://prove2.me/submissions/d771f986-8eed-4184-8bff-c6cd5c2c71cb

import Mathlib
import Definitions.hex_1f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineLeviEigenvalue
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_02.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineLeviEigenvalueStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c8.hex_44.Thm_GlobalTheory_IndLine_hasDerivAt_chi_abs_levi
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ χ : Chr F E, IsHecke F E χ → ∀ z : ℝ, ∀ γ ∈ Lines σ W,
    ∀ (γ₁ : Multiplicative ℝ →* UA σ W₁.J) (t : Multiplicative ℝ →* (AE F E)ˣ), (∀ s, IsLevi H' (t s) (γ₁ s) (γ s)) →
      ∃ c : ℂ, HasDerivAt (fun s : ℝ => (χ (t (Multiplicative.ofAdd s)) : ℂ) *
        (((absE F E (t (Multiplicative.ofAdd s)) : ℝ) ^ z : ℝ) : ℂ)) c 0 := by
  first | exact @GlobalTheory.IndLine.hasDerivAt_chi_abs_levi | exact GlobalTheory.IndLine.hasDerivAt_chi_abs_levi | (intros; apply GlobalTheory.IndLine.hasDerivAt_chi_abs_levi <;> assumption)
end _root_.GlobalTheory.T
