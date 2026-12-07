-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnrTorus.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:40:36.173859+00:00
-- url     : https://prove2.me/submissions/86f68d28-0a0c-4c62-a332-4eef6a7fddb4

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Definitions.hex_fa.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerBoundHypothesis
import Definitions.hex_eb.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerContinuity
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_c1.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundNumberField
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_b5.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerDiagonalBound
import Theorems.hex_da.hex_d0.Thm_GlobalTheory_CompanionTheory_UnrTorus_split_bound
import Theorems.hex_90.hex_18.Thm_GlobalTheory_CompanionTheory_UnrTorus_field_bound
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_67.hex_d0.Thm_GlobalTheory_CompanionTheory_NormModulus_wMod
import Theorems.hex_63.hex_d4.Thm_GlobalTheory_CompanionTheory_RankinQ_isUnit1_localChar
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_CompanionTheory_StdAddChar_isStd_inv_and_trivial_and_nontrivial
import Theorems.hex_45.hex_11.Thm_GlobalTheory_CompanionTheory_StdCharQ_stdChar
import Theorems.hex_7c.hex_16.Thm_GlobalTheory_CompanionTheory_StdThetaExists_finrank_eq_two_of_unique
import Theorems.hex_00.hex_bb.Thm_GlobalTheory_CompanionTheory_WCont_isUnit1_cAt
import Theorems.hex_83.hex_32.Thm_GlobalTheory_CompanionTheory_WCont_isUnit1_localChar
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_dc.hex_82.Thm_GroundTheory_Automorphic_GodementSection_modulus_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrTorus
namespace GlobalTheory.CompanionTheory.UnrTorus
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (m : LM c v), m.ok → m.std → Unr c v →
  ∀ y : (Qv v)ˣ, ‖m.W (dg2 y 1)‖ ≤ ‖(y : Qv v)‖⁻¹ ∧ (m.W (dg2 y 1) ≠ 0 → ‖(y : Qv v)‖ ≤ 1) := by
  intro K _ _ h2 c v m hok hstd hU y
  have hn : (modulus (y : Qv v) : ℝ) = ‖(y : Qv v)‖ :=
    GroundTheory.Automorphic.GodementSection.modulus_adicCompletion v (y : Qv v)
  rw [← hn]
  cases m with
  | @sp w₁ w₂ i₁ i₂ Φ =>
    haveI := i₁
    haveI := i₂
    obtain rfl : Φ = _ := hstd
    exact split_bound (GP.psiF v)⁻¹ (GlobalTheory.CompanionTheory.WCont.isUnit1_cAt c v w₁) (GlobalTheory.CompanionTheory.WCont.isUnit1_cAt c v w₂) y
  | @ns w i σ η Φ =>
    haveI := i
    obtain rfl : Φ = _ := hstd
    obtain ⟨hu, hσ, hη, -⟩ := hok
    have hψ : IsStd (GP.psiF v) := GlobalTheory.CompanionTheory.StdCharQ.stdChar v
    obtain ⟨hχc, hχ1, -⟩ :=
      (GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial (Qv v) _ hψ).1
    have hf : Module.finrank (Qv v) (Kv K w) = 2 :=
      GlobalTheory.CompanionTheory.StdThetaExists.finrank_eq_two_of_unique h2 v w hu
    have hcont : Continuous (algebraMap (Qv v) (Kv K w)) := continuous_adicCompletionMap v w
    have hWm := GlobalTheory.CompanionTheory.NormModulus.wMod (Qv v) _ hχc hχ1 (Kv K w) hf hcont σ hσ η hη
    exact field_bound (GP.psiF v)⁻¹ σ _ _ (GlobalTheory.CompanionTheory.WCont.isUnit1_localChar c w) hWm y
end GlobalTheory.CompanionTheory.UnrTorus
