-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitPrime.localLFactor_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:01:22.732174+00:00
-- url     : https://prove2.me/submissions/48a7561e-904c-4059-aab9-3477736a537e

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_2d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBCBaseChange
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
import Theorems.hex_7a.hex_e9.Thm_GlobalTheory_CompanionTheory_SplitPrime_ord_iota
import Theorems.hex_e0.hex_42.Thm_GlobalTheory_CompanionTheory_SplitPrime_residueCard_eq
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_e5.hex_90.Thm_GroundTheory_LocalField_quasiChar_apply_eq_of_isUnramified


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
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPrime
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CompanionTheory.SphTheta
variable (v : Pl) (w : PlK K) [hw : w.asIdeal.LiesOver v.asIdeal]
namespace GlobalTheory.CompanionTheory.SplitPrime
theorem _root_.solution (he : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hf : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) {μ : (Kv K w)ˣ →* ℂˣ} (hμ : IsUnramifiedChar μ) (s : ℂ) :
    localLFactor μ s =
      (1 - ((μ (iota v w (unifUnit (Qv v))) : ℂˣ) : ℂ) * (residueCard (Qv v) : ℂ) ^ (-s))⁻¹ := by
  rw [localLFactor_of_isUnramified hμ, quasiChar_apply_eq_of_isUnramified hμ (ord_iota v w he),
    residueCard_eq v w hf]
end GlobalTheory.CompanionTheory.SplitPrime
