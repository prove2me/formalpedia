-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fou_of_coord_5f51945b8b17
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:43:13.839833+00:00
-- url     : https://prove2.me/submissions/ce3e7744-fca3-4dde-bd4f-d96c66f9441f

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_a4.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_mem_schwartzBruhat_3b80faf2f000
import Theorems.hex_be.hex_4b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_inversion_7fc6ec27a6f1
import Theorems.hex_55.hex_9d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_joinEquiv_eq_at_reference_fc30ecb77525
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V]
  [BorelSpace V] [DecidableEq ι] (e : V ≃ₜ+ (ι → 𝔸[K]))
variable (G N : Matrix ι ι K) (χ : V → V → ℂ)
variable {G N χ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
theorem _root_.solution (hNG : N * G = 1) (hGN : G * N = 1) (hs : Gᵀ = G)
    (hχ : ∀ x y, χ x y = (adelicChar K (∑ i, e x i * (G.map (algebraMap K 𝔸[K]) *ᵥ e y) i) : ℂ))
    (dx : Measure V) (hdx : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.SelfDual dx χ)
    {f : V → ℂ} (hf : f ∘ e.symm ∈ schwartzBruhatPi K ι) :
    (fun y => ∫ x, f x * χ x y ∂dx) ∘ e.symm ∈ schwartzBruhatPi K ι ∧
      ∀ z, ∫ y, (∫ x, f x * χ x y ∂dx) * χ y z ∂dx = f (-z) := by
  obtain rfl := joinEquiv_eq_at_reference e hNG hGN hs hχ dx hdx
  exact ⟨fourier_selfDual_mem_schwartzBruhat e hNG hGN hχ hf, fourier_selfDual_inversion e hNG hGN hs hχ hf⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
