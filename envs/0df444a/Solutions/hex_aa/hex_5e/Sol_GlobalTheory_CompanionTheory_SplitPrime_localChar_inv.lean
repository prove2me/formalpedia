-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitPrime.localChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:00:52.290609+00:00
-- url     : https://prove2.me/submissions/77866458-4d57-47f8-9354-4653dd1b10ab

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_2d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBCBaseChange
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
import Theorems.hex_11.hex_34.Thm_GroundTheory_Automorphic_GodementSection_localChar_mul_inv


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
namespace GlobalTheory.CompanionTheory.SplitPrime
theorem _root_.solution (c : HeckeCharacter K) (w : PlK K) :
    localChar c⁻¹ w = (localChar c w)⁻¹ := by
  have h1 := GodementSection.localChar_mul_inv (1 : HeckeCharacter K) c w
  have h2 := GodementSection.localChar_mul_inv c c w
  rw [mul_inv_cancel, mul_inv_cancel] at h2
  rw [one_mul, h2, one_mul] at h1
  exact h1
end GlobalTheory.CompanionTheory.SplitPrime
