-- Prove2me | solution 1 for GlobalTheory.OrbitTerm.exists_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:01:35.647054+00:00
-- url     : https://prove2.me/submissions/b53f1acb-4448-402f-a35f-8b22b10a7b09

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_aa.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapInfiniteGLHaarMeasureMulLeftStatement
import Definitions.hex_20.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAutStatement
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasureInterTranslateEqZeroOfCovolumeStatement
import Definitions.hex_11.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGLStatement
import Definitions.hex_59.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteLatticeCovolumeSplitLatticeProdStatement
import Definitions.hex_a1.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLatticeCovolumeInverseIdealStatement
import Definitions.hex_9f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFundamentalDomainEmbeddedRowsLatticeStatement
import Definitions.hex_41.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralIoiCompConstDivChangeOfVarStatement
import Definitions.hex_5f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemLatticeAutSplitIffFirstColSingleStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_89.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalFormsStatement
import Definitions.hex_cf.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSinglePairOrbitContribution
import Theorems.hex_23.hex_54.Thm_GlobalTheory_OrbitTerm_mul_ne_self
import Theorems.hex_29.hex_f0.Thm_GlobalTheory_DetSlab_detNorm_mul
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_71.hex_38.Thm_GlobalTheory_HaarLeftInv_detNorm_mul
import Theorems.hex_73.hex_9a.Thm_GlobalTheory_LatDom_detNorm_mul
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm
import Theorems.hex_d4.hex_b1.Thm_GlobalTheory_LatDom_measurable_mul_left
import Theorems.hex_8c.hex_da.Thm_GlobalTheory_OrbitTerm_countable_autGL
import Theorems.hex_94.hex_ce.Thm_GlobalTheory_OrbitTerm_detNorm_mul
import Theorems.hex_91.hex_9e.Thm_GlobalTheory_OrbitTerm_detNorm_pos_of_mem_autGL
import Theorems.hex_33.hex_f9.Thm_GlobalTheory_OrbitTerm_exists_inv_mem_autGL
import Theorems.hex_f3.hex_9e.Thm_GlobalTheory_OrbitTerm_haarGL_restrict
import Theorems.hex_97.hex_d0.Thm_GlobalTheory_OrbitTerm_matInf_mul_assoc
import Theorems.hex_4b.hex_f7.Thm_GlobalTheory_OrbitTerm_measurableSet_detNorm_pos
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_OrbitTerm_measurable_detNorm
import Theorems.hex_9d.hex_17.Thm_GlobalTheory_OrbitTerm_measurable_mul_left
import Theorems.hex_aa.hex_a4.Thm_GlobalTheory_OrbitTerm_mul_mem_autGL
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_OrbitTerm_oneInf_mul
import Theorems.hex_45.hex_7e.Thm_GlobalTheory_T_detNorm_eq_one_of_mem_autGL_var
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_T_exists_scalarStable_latticeAutomorphismFundamentalDomain
import Theorems.hex_42.hex_05.Thm_GlobalTheory_T_leftQuotientCovolume_withDensity_detNormSq
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_T_map_infiniteGLHaarMeasure_mul_left
import Theorems.hex_7c.hex_81.Thm_GlobalTheory_T_measure_inter_translate_eq_zero_of_covolume


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.OrbitTerm
theorem _root_.solution (hE : IsTotallyComplex E) {k : ℕ} (hk : 1 ≤ k) (Λ : Submodule (𝓞 E) (Fin k → E))
    (hΛ : Submodule.IsLattice E Λ) : ∃ D : Set (MatInf E k), MeasurableSet D ∧
      (∀ g, 0 < detNorm E k g → ∃ γ ∈ autGL E k Λ, γ * g ∈ D) ∧
      (∀ γ ∈ autGL E k Λ, γ ≠ oneInf E k → haarGL E k {x | x ∈ D ∧ γ * x ∈ D} = 0) ∧
      ∀ F : ℝ → ENNReal, Measurable F → ∫⁻ h in D, F (detNorm E k h) ∂(haarGL E k) =
        slabVol E k Λ * ∫⁻ t in Set.Ioi (0 : ℝ), F t / ENNReal.ofReal t := by
  obtain ⟨D, hDm, hDU, hcov, -, hint⟩ := GlobalTheory.T.exists_scalarStable_latticeAutomorphismFundamentalDomain E hE k Λ hΛ
  rw [haarGL_restrict hk] at hint
  have hUinv : ∀ γ ∈ autGL E k Λ, ∀ x ∈ {g | 0 < detNorm E k g}, γ * x ∈ {g | 0 < detNorm E k g} :=
    fun γ hγ x hx => by
      show 0 < detNorm E k (γ * x)
      rw [detNorm_mul]; exact mul_pos (detNorm_pos_of_mem_autGL hγ) hx
  refine ⟨D, hDm, hcov, fun γ hγ hne => ?_, fun F hF => ?_⟩
  · haveI : BorelSpace (Fin k → ℂ) := inferInstance
    haveI : BorelSpace (Fin k → Fin k → ℂ) := inferInstance
    haveI : BorelSpace (InfinitePlace E → Fin k → Fin k → ℂ) := inferInstance
    haveI : MeasurableSpace.CountablyGenerated (InfinitePlace E → Fin k → Fin k → ℂ) := inferInstance
    haveI : MeasurableSpace.SeparatesPoints (InfinitePlace E → Fin k → Fin k → ℂ) := inferInstance
    haveI : MeasurableSpace.CountablySeparated (MatInf E k) :=
      inferInstanceAs (MeasurableSpace.CountablySeparated (InfinitePlace E → Fin k → Fin k → ℂ))
    refine GlobalTheory.T.measure_inter_translate_eq_zero_of_covolume (MatInf E k) (autGL E k Λ) (haarGL E k) {g | 0 < detNorm E k g} D (countable_autGL Λ)
      (fun γ _ => measurable_mul_left γ) (fun γ hγ => GlobalTheory.T.map_infiniteGLHaarMeasure_mul_left E k γ (detNorm_pos_of_mem_autGL hγ))
      (fun γ hγ δ hδ => ⟨γ * δ, mul_mem_autGL hγ hδ, fun x => matInf_mul_assoc _ _ _⟩) (fun γ hγ => ?_)
      measurableSet_detNorm_pos hUinv hDm hDU (fun A hA hAU hAi => ?_) γ hγ fun x hx => mul_ne_self hne hx
    · obtain ⟨δ, hδ, h1, h2⟩ := exists_inv_mem_autGL hγ
      exact ⟨δ, hδ, fun x => by rw [← matInf_mul_assoc, h1, oneInf_mul],
        fun x => by rw [← matInf_mul_assoc, h2, oneInf_mul]⟩
    · have := hint (fun _ => 1) A (measurable_const.indicator measurableSet_detNorm_pos) (fun _ _ _ _ => rfl)
        hA hAU hAi
      rwa [setLIntegral_one, show (fun _ : MatInf E k => (1 : ENNReal)) = 1 from rfl, withDensity_one] at this
  · have h1 := hint (fun h => F (detNorm E k h)) {g | 0 < detNorm E k g}
      ((hF.comp measurable_detNorm).indicator measurableSet_detNorm_pos)
      (fun γ hγ g _ => by rw [detNorm_mul, GlobalTheory.T.detNorm_eq_one_of_mem_autGL_var E hE k Λ hΛ γ hγ, one_mul])
      measurableSet_detNorm_pos subset_rfl hUinv
    rw [Set.inter_eq_right.2 hDU, GlobalTheory.T.leftQuotientCovolume_withDensity_detNormSq E hE k hk Λ hΛ F hF] at h1
    exact h1.symm
end GlobalTheory.OrbitTerm
