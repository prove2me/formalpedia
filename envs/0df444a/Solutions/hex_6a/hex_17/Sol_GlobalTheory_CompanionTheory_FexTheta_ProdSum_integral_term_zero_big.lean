-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.ProdSum.integral_term_zero_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:34.451489+00:00
-- url     : https://prove2.me/submissions/21d36e93-eed5-4275-a5e2-32539e78b188

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
import Theorems.hex_b4.hex_d6.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_one_mem_unQ
import Theorems.hex_b0.hex_2e.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_tu_of_mem
import Theorems.hex_40.hex_d3.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_tu_of_notMem
import Theorems.hex_2a.hex_bc.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_mulSupport_subset
import Theorems.hex_ee.hex_c9.Thm_GlobalTheory_CompanionTheory_ThetaUnits_muU_finite_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.ProdSum
open GlobalTheory.CompanionTheory.ThetaUnits
namespace GlobalTheory.CompanionTheory.FexTheta.ProdSum
theorem _root_.solution {Sv B : Finset Pl} {f : ∀ v : Pl, (Qv v)ˣ → ℂ}
    (hB : ∀ v ∉ B, v ∉ Sv ∧ f v 1 = 1) (m : Pl →₀ ℤ) {v : Pl}
    (hv : ∀ u ∈ unQ v, f v (unifUnit (Qv v) ^ (m v) * u) = 0) :
    ∫ u, ∏ᶠ v, f v (tu Sv m u v) ∂muU Sv = 0 := by
  classical
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(muU_finite_units Sv).2.1] with u hu
  refine finprod_eq_zero _ v ?_ ((B ∪ m.support).finite_toSet.subset
    (mulSupport_subset hB m u Finset.subset_union_left ?_))
  · by_cases h : v ∈ Sv
    · rw [tu_of_mem m u h]
      exact hv _ (hu ⟨v, h⟩)
    · rw [tu_of_notMem m u h]
      have := hv 1 (one_mem_unQ v)
      rwa [mul_one] at this
  · intro w hw
    by_contra h
    exact hw (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))
end GlobalTheory.CompanionTheory.FexTheta.ProdSum
