-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.SplitSph.sphs_direct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:23:25.785189+00:00
-- url     : https://prove2.me/submissions/0e065e8f-e045-4346-9968-72ec5eabfff1

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_ee.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitStandardVector
import Definitions.hex_91.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSphericalVectorTheta
import Theorems.hex_4c.hex_5c.Thm_GlobalTheory_CompanionTheory_SplitStandardVector_indicator_eq_phiS
import Theorems.hex_58.hex_e9.Thm_GlobalTheory_CompanionTheory_SplitStandardVector_sphN_WcS_phiS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.SplitSph
namespace GlobalTheory.CompanionTheory.SphTheta.SplitSph
theorem _root_.solution : Ad3.K.QuadraticBaseChangeGL3.Th.SPHS := by
  intro F _ _ _ _ _ _ _ χ hχ hχ1 hcond c₁ c₂ h₁ h₂
  rw [GlobalTheory.CompanionTheory.SplitStandardVector.indicator_eq_phiS]
  exact GlobalTheory.CompanionTheory.SplitStandardVector.sphN_WcS_phiS χ c₁ c₂ ⟨hχ, hχ1, hcond⟩ h₁ h₂
end GlobalTheory.CompanionTheory.SphTheta.SplitSph
