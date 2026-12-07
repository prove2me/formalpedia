-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitStandardVector.WcS_std_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:58:46.514596+00:00
-- url     : https://prove2.me/submissions/dc9d8521-7c9b-46e2-bec4-dc996d6e515d

import Mathlib
import Definitions.hex_69.hex_20.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_CasselmanShalikaStandardVector
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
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
import Definitions.hex_45.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AddCharConductorInv
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
import Definitions.hex_3f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCpowLtOne
import Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LfVInert
import Definitions.hex_da.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RamifiedQuadraticExtensionUniformizer
import Definitions.hex_43.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticExtensionUniformizerValuationStatement
import Definitions.hex_73.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactWhittakerMemSphericalSpanStatement
import Definitions.hex_ee.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitStandardVector
import Theorems.hex_4c.hex_5c.Thm_GlobalTheory_CompanionTheory_SplitStandardVector_indicator_eq_phiS
import Theorems.hex_58.hex_e9.Thm_GlobalTheory_CompanionTheory_SplitStandardVector_sphN_WcS_phiS
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_6e.hex_d4.Thm_GlobalTheory_CompanionTheory_SphTheta_hasCompactSupport_phiS
import Theorems.hex_5f.hex_c8.Thm_GlobalTheory_CompanionTheory_SphTheta_isLocallyConstant_phiS
import Theorems.hex_35.hex_68.Thm_GlobalTheory_CompanionTheory_SphericalSpan_eq_mul_sphericalWhittaker
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_CompanionTheory_StdAddChar_isStd_inv_and_trivial_and_nontrivial
import Theorems.hex_3f.hex_ce.Thm_GlobalTheory_T_compact_whittaker_mem_spherical_span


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
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitStandardVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SplitStandardVector
theorem _root_.solution (χ : AddChar F Circle) (hχ : Ad3.IsStd χ) (c₁ c₂ : Fˣ →* ℂˣ) (u₁ : IsUnit1 c₁)
    (u₂ : IsUnit1 c₂) (r₁ : IsUnramifiedChar c₁) (r₂ : IsUnramifiedChar c₂) (g : GL (Fin 2) F) :
    GL2LocalData.WcS χ c₁ c₂ (Set.indicator {x : F × F | x.1 ∈ 𝒪[F] ∧ x.2 ∈ 𝒪[F]} 1) g =
      Spherical.sphericalWhittaker (Circle.coeHom.compAddChar χ)
        ![c₁ (unifUnit F), c₂ (unifUnit F)] g := by
  rw [indicator_eq_phiS]
  obtain ⟨-, h1, h2⟩ := GlobalTheory.CompanionTheory.StdAddChar.isStd_inv_and_trivial_and_nontrivial F χ hχ
  have hs := sphN_WcS_phiS χ c₁ c₂ hχ r₁ r₂
  have hm := GlobalTheory.T.compact_whittaker_mem_spherical_span F χ hχ c₁ c₂ u₁ u₂ r₁ r₂ phiS isLocallyConstant_phiS
    hasCompactSupport_phiS
  have := GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker F 2 _ h1 h2 _ _ hm
    (fun g k hk => hs.1 k hk g) g
  rwa [hs.2, one_mul] at this
end GlobalTheory.CompanionTheory.SplitStandardVector
