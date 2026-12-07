-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.Orbit.Ln_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:02.57759+00:00
-- url     : https://prove2.me/submissions/ac14a5dc-d47f-450a-9d2e-ba0b9d56fdd3

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_72.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnulusCosetDecomposition
import Theorems.hex_62.hex_66.Thm_GroundTheory_LocalField_mul_mem_valBall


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Orbit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WS.Orbit
theorem _root_.solution {n : ℤ} {a : F} {v : F × F} (ha : a ∈ valBall F 0) (hv : v ∈ Ln F n) :
    a • v ∈ Ln F n := by
  have h1 := mul_mem_valBall ha hv.1
  have h2 := mul_mem_valBall ha hv.2
  rw [zero_add] at h1 h2
  exact ⟨h1, h2⟩
end GlobalTheory.CompanionTheory.WS.Orbit
