-- Prove2me | solution 1 for GlobalTheory.T.span_set_eq_lattice_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:05.808633+00:00
-- url     : https://prove2.me/submissions/b009d528-900a-4fc4-bec3-d19567889ade

import Mathlib
import Definitions.hex_89.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimage
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_85.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSetEqLatticePreimageStatement
import Theorems.hex_67.hex_79.Thm_GlobalTheory_CompanionTheory_WS_spanSet_eq_preimage_Ln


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (n : ℤ) (x : F × F), ∃ h : GL (Fin 2) F, GlobalTheory.CompanionTheory.WS.spanSet n x = GlobalTheory.CompanionTheory.WS.rowAct h ⁻¹' GlobalTheory.CompanionTheory.WS.Ln F 0 := by
  first | exact @GlobalTheory.CompanionTheory.WS.spanSet_eq_preimage_Ln | exact GlobalTheory.CompanionTheory.WS.spanSet_eq_preimage_Ln | (intros; apply GlobalTheory.CompanionTheory.WS.spanSet_eq_preimage_Ln <;> assumption)
end _root_.GlobalTheory.T
