-- Prove2me | solution 1 for GlobalTheory.T.siegel_set_uniform_smooth_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:50.130683+00:00
-- url     : https://prove2.me/submissions/b9823bac-6d51-4d45-b96f-83b349508ab6

import Mathlib
import Definitions.hex_fb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelSetUniformSmoothBound
import Definitions.hex_72.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GoodConstOfAniso
import Definitions.hex_f1.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelSetUniformSmoothBoundStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_48.hex_cc.Thm_GlobalTheory_CompanionTheory_RapidDecay_Mean_mean_value
import Theorems.hex_90.hex_68.Thm_GlobalTheory_CuspGeo_MeanValue_mean_value
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_0c.hex_d9.Thm_GlobalTheory_RealWeil_Vacuum_mean_value


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RapidDecay
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∃ (m : ℕ) (b : Fin m → ℝ → GAd σ J) (Ω₀ : Set (GAd σ J)) (C δ₁ : ℝ), (∀ i, IsRealLine σ J (b i)) ∧ IsCompact Ω₀ ∧ 0 < δ₁ ∧ 0 ≤ C ∧ ∀ ψ : GAd σ J → ℂ, GlobalTheory.UAut.IsSm σ J ψ → ∀ (g u : GAd σ J) (δ : ℝ), 0 ≤ δ → δ ≤ δ₁ → CloseInf σ J u δ → ∀ c : Fin m → ℝ, (∀ i, ∀ x ∈ Ω₀, ‖lineDer (b i) ψ (g * x)‖ ≤ c i) → ‖ψ (g * u) - ψ g‖ ≤ C * δ * ∑ i, c i := by
  first | exact @GlobalTheory.CompanionTheory.RapidDecay.Mean.mean_value | exact GlobalTheory.CompanionTheory.RapidDecay.Mean.mean_value | (intros; apply GlobalTheory.CompanionTheory.RapidDecay.Mean.mean_value <;> assumption)
end _root_.GlobalTheory.T
