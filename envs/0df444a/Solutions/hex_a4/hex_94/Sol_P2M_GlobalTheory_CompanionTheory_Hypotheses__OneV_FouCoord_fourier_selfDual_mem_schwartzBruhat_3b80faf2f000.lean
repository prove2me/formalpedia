-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_mem_schwartzBruhat_3b80faf2f000
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:10:42.417516+00:00
-- url     : https://prove2.me/submissions/22cc521e-4087-446a-9c47-abe299907ed3

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_96.hex_d6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_fourier_selfDual_coordinates_a2a49a2f0d9b
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_34.hex_17.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_mem_schwartzBruhatPi
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_fc.hex_e8.Thm_P2M_GroundTheory_Heights__Theta_comp_mulVec_mem_schwartzBruhatPi_00415902661a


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
theorem _root_.solution (hNG : N * G = 1) (hGN : G * N = 1)
    (hχ : ∀ x y, χ x y = (adelicChar K (∑ i, e x i * (G.map (algebraMap K 𝔸[K]) *ᵥ e y) i) : ℂ))
    {f : V → ℂ} (hf : f ∘ e.symm ∈ schwartzBruhatPi K ι) :
    (fun y => ∫ x, f x * χ x y ∂(mu0 e)) ∘ e.symm ∈ schwartzBruhatPi K ι := by
  rw [fourier_selfDual_coordinates e hχ]
  exact comp_mulVec_mem_schwartzBruhatPi G N hNG hGN (adelicFourierPi_mem_schwartzBruhatPi hf)
end GlobalTheory.CompanionTheory.Hypotheses₂.OneV.FouCoord
