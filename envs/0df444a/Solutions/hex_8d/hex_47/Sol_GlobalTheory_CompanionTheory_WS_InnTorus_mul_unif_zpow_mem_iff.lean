-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.InnTorus.mul_unif_zpow_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:08.897844+00:00
-- url     : https://prove2.me/submissions/a73a961d-93f8-4781-8b7b-6d0ebc72c001

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_1b.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLatticeTorusFormula
import Theorems.hex_af.hex_20.Thm_GlobalTheory_CompanionTheory_WS_InnTorus_unif_ne_zero
import Theorems.hex_74.hex_1b.Thm_GlobalTheory_CompanionTheory_WS_InnTorus_ord_mul_unif_zpow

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS
open GlobalTheory.CompanionTheory.WS.InnTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WS.InnTorus
theorem _root_.solution {x : F} (hx : x ≠ 0) (k : ℤ) :
    x * (GLnLocal.uniformizer F : F) ^ k ∈ valBall F 0 ↔ -k ≤ ord x := by
  rw [mem_valBall_iff_le_ord (mul_ne_zero hx (zpow_ne_zero _ unif_ne_zero)), ord_mul_unif_zpow hx]
  omega
end GlobalTheory.CompanionTheory.WS.InnTorus
