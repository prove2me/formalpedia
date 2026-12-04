-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split.scalar_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:43.481399+00:00
-- url     : https://prove2.me/submissions/a3421aca-26e6-44a0-8a67-90e0591f0ace

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_ad.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorelStatement
import Definitions.hex_da.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianBlockDecompositionHomeomorph
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStage GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split
theorem _root_.solution {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (lam : Measure A) (κ : Measure B)
    [SigmaFinite lam] :
    MeasurePreserving (fun r : A => (((fun _ => r), fun p => isEmptyElim p) : (Fin 1 → A) × (UT 1 → B)))
      lam ((Measure.pi fun _ : Fin 1 => lam).prod (Measure.pi fun _ : UT 1 => κ)) := by
  have h1 := (measurePreserving_funUnique lam (Fin 1)).symm
  have h2 : MeasurePreserving (fun f : Fin 1 → A => ((f, fun p => isEmptyElim p) : (Fin 1 → A) × (UT 1 → B)))
      (Measure.pi fun _ : Fin 1 => lam)
      ((Measure.pi fun _ : Fin 1 => lam).prod (Measure.pi fun _ : UT 1 => κ)) := by
    have hd : Measure.pi (fun _ : UT 1 => κ) = Measure.dirac (fun p => isEmptyElim p) :=
      Measure.pi_of_empty _ _
    rw [hd, Measure.prod_dirac]
    exact ⟨by fun_prop, rfl⟩
  exact h2.comp h1
end GlobalTheory.CompanionTheory.WeilSiegel.HypStage.Split
