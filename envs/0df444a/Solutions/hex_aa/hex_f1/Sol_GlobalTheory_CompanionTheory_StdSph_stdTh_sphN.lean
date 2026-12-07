-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdSph.stdTh_sphN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:53:04.995372+00:00
-- url     : https://prove2.me/submissions/768bc077-2dac-4029-aa06-f202fac5a302

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_cd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BndIUnits
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_80.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableIntIndMul
import Definitions.hex_63.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalSplitOfPointwise
import Definitions.hex_45.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsQuadCharUnramified
import Definitions.hex_37.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdChEOfOrdUnif
import Definitions.hex_db.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorHalfNeZero
import Definitions.hex_2e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedQuadraticUniformizerOrder
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_56.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitOrInertOfUnramified
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Definitions.hex_2b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaSpherical
import Theorems.hex_82.hex_bd.Thm_GlobalTheory_CompanionTheory_StdSph_indicator_eq_intInd
import Theorems.hex_9b.hex_70.Thm_GlobalTheory_CompanionTheory_StdSph_indicator_eq_phiS
import Theorems.hex_22.hex_10.Thm_GlobalTheory_CompanionTheory_StdSph_split_sph
import Theorems.hex_3f.hex_f5.Thm_GlobalTheory_CompanionTheory_StdSph_inert_sph
import Theorems.hex_96.hex_37.Thm_GlobalTheory_CompanionTheory_LamUnr_lamE_eq_one
import Theorems.hex_95.hex_1b.Thm_GlobalTheory_CompanionTheory_QuadPlace_split_or_inert_of_unramified
import Theorems.hex_a4.hex_e8.Thm_GlobalTheory_CompanionTheory_SphStd_isStd_psiF_inv
import Theorems.hex_f5.hex_39.Thm_GlobalTheory_CompanionTheory_SphTheta_UnramQuad_exists_quadChar_unramified
import Theorems.hex_b2.hex_3a.Thm_GlobalTheory_CompanionTheory_SphTheta_isStd_chE_of_ord_unif
import Theorems.hex_1a.hex_8a.Thm_GlobalTheory_CompanionTheory_SphTheta_isUnramifiedChar_comp_unitsMap
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md KA lc)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory.CompanionTheory.GL2Factorization
open GlobalTheory.CompanionTheory.SphTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdSph
namespace GlobalTheory.CompanionTheory.StdSph
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (c : HeckeCharacter K) (v : Pl), Ad3.K.QuadraticBaseChangeGL3.Th.Unr c v →
      ∀ W' : GL (Fin 2) (Qv v) → ℂ, Ad3.K.QuadraticBaseChangeGL3.Th.StdTh c v W' → SphN W' := by
  intro K _ _ h2 c v hv W' hth
  rcases hth with ⟨w₁, w₂, h₁, h₂, hne, rfl⟩ | ⟨w, hw, huniq, σ, η, hσ, hη, rfl⟩
  · haveI := h₁
    haveI := h₂
    rw [indicator_eq_phiS]
    exact split_sph (Qv v) (GP.psiF v)⁻¹ (cAt c v w₁) (cAt c v w₂) (GlobalTheory.CompanionTheory.SphStd.isStd_psiF_inv v)
      (GlobalTheory.CompanionTheory.SphTheta.isUnramifiedChar_comp_unitsMap (Qv v) (Kv K w₁) (localChar c w₁) (hv w₁).1)
      (GlobalTheory.CompanionTheory.SphTheta.isUnramifiedChar_comp_unitsMap (Qv v) (Kv K w₂) (localChar c w₂) (hv w₂).1)
  · haveI := hw
    rcases GlobalTheory.CompanionTheory.QuadPlace.split_or_inert_of_unramified K h2 v (fun w _ => (hv w).2) with
      ⟨w₁, w₂, h₁, h₂, hne⟩ | ⟨w₀, hw₀, -, hf, hord⟩
    · exact absurd ((huniq w₁ h₁).trans (huniq w₂ h₂).symm) hne
    · obtain rfl := huniq w₀ hw₀
      have hcont := GroundTheory.Global.continuous_adicCompletionMap v w₀
      obtain ⟨η', hη'⟩ := GlobalTheory.CompanionTheory.SphTheta.UnramQuad.exists_quadChar_unramified (Qv v) (Kv K w₀) hf hcont hord
      have hηη : η = η' := by
        ext a
        rw [hη a, hη'.1 a]
      subst hηη
      have hχ := GlobalTheory.CompanionTheory.SphStd.isStd_psiF_inv v
      have hstd := GlobalTheory.CompanionTheory.SphTheta.isStd_chE_of_ord_unif (Qv v) (Kv K w₀) hf hcont hord _ hχ
      have hlam : GL2LocalData.lamE (Kv K w₀) (GP.psiF v)⁻¹ η = 1 :=
        GlobalTheory.CompanionTheory.LamUnr.lamE_eq_one (Qv v) (Kv K w₀) _ η hχ hstd hη'.2.1 hη'.2.2.1
      rw [hlam, indicator_eq_intInd]
      exact inert_sph (Qv v) (Kv K w₀) hf hcont hord _ η σ (localChar c w₀) hσ hχ (hv w₀).1 hη'
end GlobalTheory.CompanionTheory.StdSph
