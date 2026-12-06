-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_isSchwartzBruhat_iff_bf07b0e3c729
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:20:11.633481+00:00
-- url     : https://prove2.me/submissions/cfa2ea3a-29d8-429f-bfd6-a78e84c4cdac

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_1f.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsTraceFormGramMatrixInBasis
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Definitions.hex_2f.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralSelfDualEqAdelicFourier
import Theorems.hex_a5.hex_93.Thm_GlobalTheory_Published_SiegelOneVector_isSchwartzBruhat_of_prod
import Theorems.hex_5b.hex_1a.Thm_GroundTheory_Automorphic_GJMatrix_mem_finiteSchwartzBruhatPi
import Theorems.hex_41.hex_80.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_mem
import Theorems.hex_f2.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_exists_schwartz_of_arch_b613d9476c62
import Theorems.hex_1c.hex_3d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_finPartPi_crd_2d0f7bbb52d7
import Theorems.hex_a9.hex_58.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_infPartPi_crd_998eaaf4884e
import Theorems.hex_c4.hex_ba.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_isSchwartzArch_of_schwartz_97e309134500
import Theorems.hex_5d.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_sb_add_e0f3faf7078a
import Theorems.hex_ff.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_sb_smul_75b79bb99b2a
import Theorems.hex_2c.hex_0b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_FouCoord_sb_zero_63d7fd87b95f
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxSize 1000
set_option maxSynthPendingDepth 1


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable {M n : ℕ}
variable [NumberField E]
theorem solution {d : ℕ} (b : Module.Basis (Fin d) F E)
    (Φ : (Fin 1 → Fin M → AF F ⊗[F] E) → ℂ) :
    IsSchwartzBruhat Φ ↔ Φ ∘ (crd (AF F) b M).symm ∈ schwartzBruhatPi F (Fin M × Fin d) := by
  constructor
  · rintro ⟨k, Φinf, Φf, hi, hf, hs⟩
    choose φ hφ using fun i => exists_schwartz_of_arch b (hi i)
    have hg : ∀ i, Φf i ∘ (crd (Af F) b M).symm ∈ finiteSchwartzBruhatPi F := fun i =>
      (mem_finiteSchwartzBruhatPi F).2 ⟨(hf i).1.comp_continuous (crd (Af F) b M).symm.continuous,
        (hf i).2.comp_homeomorph (crd (Af F) b M).symm.toHomeomorph⟩
    have key : Φ ∘ (crd (AF F) b M).symm =
        ∑ i, schwartzBruhatTensorPi (φ i) (Φf i ∘ (crd (Af F) b M).symm) := by
      funext x
      obtain ⟨X, rfl⟩ := (crd (AF F) b M).surjective x
      simp only [Function.comp_apply, ContinuousAddEquiv.symm_apply_apply, Finset.sum_apply,
        schwartzBruhatTensorPi, infPartPi_crd, finPartPi_crd, hφ, hs]
    rw [key]
    exact Submodule.sum_mem _ fun i _ => schwartzBruhatTensorPi_mem _ (hg i)
  · intro h
    have main : ∀ f ∈ schwartzBruhatPi F (Fin M × Fin d),
        IsSchwartzBruhat (f ∘ crd (AF F) b M) := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem G hG =>
        obtain ⟨φ, g, hg, rfl⟩ := hG
        obtain ⟨g1, g2⟩ := (mem_finiteSchwartzBruhatPi F).1 hg
        refine isSchwartzBruhat_of_prod (isSchwartzArch_of_schwartz b φ)
          (Φf := g ∘ crd (Af F) b M) ⟨g1.comp_continuous (crd (Af F) b M).continuous,
            g2.comp_homeomorph (crd (Af F) b M).toHomeomorph⟩ fun X => ?_
        simp only [Function.comp_apply, schwartzBruhatTensorPi, infPartPi_crd, finPartPi_crd]
      | zero => exact sb_zero
      | add G H _ _ hG hH => exact sb_add hG hH
      | smul c G _ hG => exact sb_smul c hG
    have := main _ h
    convert this using 1
    funext X
    simp
