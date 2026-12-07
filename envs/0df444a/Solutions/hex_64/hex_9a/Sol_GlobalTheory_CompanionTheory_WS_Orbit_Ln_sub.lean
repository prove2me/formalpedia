-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.Orbit.Ln_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:30.368482+00:00
-- url     : https://prove2.me/submissions/2b8fe151-45f6-420b-811d-487243a92a0f

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_72.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnulusCosetDecomposition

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
theorem _root_.solution {n : ℤ} {v w : F × F} (hv : v ∈ Ln F n) (hw : w ∈ Ln F n) : v - w ∈ Ln F n :=
  ⟨sub_mem hv.1 hw.1, sub_mem hv.2 hw.2⟩
end GlobalTheory.CompanionTheory.WS.Orbit
