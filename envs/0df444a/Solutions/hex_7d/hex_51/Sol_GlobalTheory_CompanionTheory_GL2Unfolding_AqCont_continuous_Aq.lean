-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GL2Unfolding.AqCont.continuous_Aq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:43.333026+00:00
-- url     : https://prove2.me/submissions/c1c5ed5a-6cc2-496b-87d5-e3a6503e1b83

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_51.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIwasawaPullback
import Definitions.hex_82.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DampedWhittakerLimitAsTwistVanishes
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOuterZetaIntegrand
import Theorems.hex_0a.hex_45.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_AqCont_cont_det
import Theorems.hex_1e.hex_31.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_AqCont_continuous_second_vector_GL2
import Theorems.hex_ad.hex_aa.Thm_GlobalTheory_CompanionTheory_GL2Unfolding_AqCont_cont_wR
import Theorems.hex_a7.hex_89.Thm_GlobalTheory_CompanionTheory_BochIw_cont_hI
import Theorems.hex_67.hex_25.Thm_GlobalTheory_CompanionTheory_DampedWhittakerLimit_continuous_mp
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GL2Unfolding.AqCont
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GL2Unfolding.AqCont
theorem _root_.solution : ForS fun F _ _ _ _ _ _ ψ => ∀ (W₀ W' : GL (Fin 2) F → ℂ) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (s : ℂ),
  Continuous W₀ → Continuous W' → Continuous (fun q : Matrix (Fin 2) (Fin 2) F × (Fin 2 → F) => pFT ψ Φ q.1 q.2) →
  Continuous (Aq ψ W₀ W' Φ s) := by
  intro F _ _ _ _ _ _ ψ _ W₀ W' Φ s hW₀ hW' hP
  have hg : Continuous fun q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F => q.2 := continuous_snd
  have hh : Continuous fun q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F => hI q.1 * q.2⁻¹ :=
    (GlobalTheory.CompanionTheory.BochIw.cont_hI.comp continuous_fst).mul continuous_snd.inv
  have hhg : Continuous fun q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F =>
      hI q.1 * q.2⁻¹ * q.2 := hh.mul hg
  have hm1 : Continuous fun q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F =>
      mp (GeneralLinearGroup.det q.2) (s + 1 / 2) :=
    (GlobalTheory.CompanionTheory.DampedWhittakerLimit.continuous_mp (s + 1 / 2)).comp (cont_det.comp hg)
  have hm2 : Continuous fun q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F =>
      mp (GeneralLinearGroup.det (hI q.1 * q.2⁻¹)) s :=
    (GlobalTheory.CompanionTheory.DampedWhittakerLimit.continuous_mp s).comp (cont_det.comp hh)
  have hw : Continuous fun q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F =>
      ((GlobalTheory.CompanionTheory.DampedZetaMajorant.wR q.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (cont_wR.comp continuous_fst)
  have hp : Continuous fun q : (Fˣ × Fˣ × GL (Fin 2) F) × GL (Fin 2) F =>
      pFT ψ Φ q.2.val (e2r (hI q.1 * q.2⁻¹)) :=
    hP.comp ((Units.continuous_val.comp hg).prodMk (continuous_second_vector_GL2.comp hh))
  unfold Aq Bq
  exact hm1.mul (hw.mul ((((hW₀.comp hh).mul (hW'.comp hhg)).mul hp).mul hm2))
end GlobalTheory.CompanionTheory.GL2Unfolding.AqCont
