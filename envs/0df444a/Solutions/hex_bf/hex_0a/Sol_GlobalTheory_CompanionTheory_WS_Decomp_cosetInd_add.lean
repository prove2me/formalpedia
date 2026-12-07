-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WS.Decomp.cosetInd_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:06.59105+00:00
-- url     : https://prove2.me/submissions/9ab6812d-3d68-4f5b-8c6d-b4c9404720ce

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_b8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzBruhatPlaneCosetSpan
import Theorems.hex_28.hex_20.Thm_GlobalTheory_CompanionTheory_WS_Decomp_add_mem_Ln
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_CompanionTheory_WS_Decomp_neg_mem_Ln
import Theorems.hex_c0.hex_c9.Thm_GlobalTheory_CompanionTheory_WS_Decomp_cosetInd_of_mem
import Theorems.hex_92.hex_24.Thm_GlobalTheory_CompanionTheory_WS_Decomp_cosetInd_of_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.Decomp
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.WS.Decomp
theorem _root_.solution {n : ℤ} (x y : F × F) {h : F × F} (hh : h ∈ Ln F n) :
    cosetInd n x (y + h) = cosetInd n x y := by
  by_cases hy : y - x ∈ Ln F n
  · rw [cosetInd_of_mem hy, cosetInd_of_mem]
    rw [show y + h - x = (y - x) + h by abel]
    exact add_mem_Ln hy hh
  · rw [cosetInd_of_notMem hy, cosetInd_of_notMem]
    intro hyh
    apply hy
    have := add_mem_Ln hyh (neg_mem_Ln hh)
    rwa [show y + h - x + -h = y - x by abel] at this
end GlobalTheory.CompanionTheory.WS.Decomp
