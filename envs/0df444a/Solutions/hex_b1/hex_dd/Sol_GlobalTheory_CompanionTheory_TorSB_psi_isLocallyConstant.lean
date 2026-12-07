-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorSB.psi_isLocallyConstant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:07.34673+00:00
-- url     : https://prove2.me/submissions/b35d694c-2447-4d5e-8730-07afe6409d96

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_95.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetThreePointsEqExpansion
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_82.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecSet
import Definitions.hex_20.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorIsLocallyConstant
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.SmallSec
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorSB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.TorSB
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) :
    IsLocallyConstant fun r : F => ((ψ r : Circle) : ℂ) := by
  have h := isTrivialOn_addCharConductor hψ.1 hψ.2.1
  rw [hψ.2.2] at h
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => y - x) ⁻¹' (valBall F 0 : Set F),
    (isOpen_valBall 0).preimage (continuous_id.sub continuous_const), ?_, fun y hy => ?_⟩
  · show x - x ∈ valBall F 0
    rw [sub_self]
    exact (valBall F 0).zero_mem
  · have h1 : ψ (y - x) = 1 := h _ hy
    have h2 : y = x + (y - x) := by ring
    show ((ψ y : Circle) : ℂ) = ((ψ x : Circle) : ℂ)
    rw [h2, AddChar.map_add_eq_mul, h1, mul_one]
end GlobalTheory.CompanionTheory.TorSB
