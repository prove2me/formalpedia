-- Prove2me | solution 1 for GlobalTheory.UnipAvg.isMulRightInvariant_of_covolume_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:58:59.201379+00:00
-- url     : https://prove2.me/submissions/22686621-859c-43eb-911d-ecba9da64acf

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {U : Type*} [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
namespace GlobalTheory.UnipAvg
theorem _root_.solution (ν : Measure U) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (U₀ : Subgroup U) [Countable U₀] {D : Set U} (hD : IsFundamentalDomain U₀ D ν) (hνD : ν D = 1) :
    ν.IsMulRightInvariant := by
  haveI : SMulInvariantMeasure U₀ U ν := ⟨fun γ s _ => measure_preimage_mul ν (γ : U) s⟩
  refine ⟨fun u => ?_⟩
  have hD' : IsFundamentalDomain U₀ ((· * u) ⁻¹' D) ν :=
    hD.preimage_of_equiv (quasiMeasurePreserving_mul_right ν u) (e := id) Function.bijective_id
      (fun g x => mul_assoc (g : U) x u)
  have h1 : (ν.map (· * u)) D = 1 := by
    have := (MeasurableEquiv.mulRight u).map_apply (μ := ν) D
    simp only [MeasurableEquiv.coe_mulRight] at this
    rw [this, hD'.measure_eq hD, hνD]
  haveI : SigmaFinite (ν.map (· * u)) := (MeasurableEquiv.mulRight u).sigmaFinite_map
  have h := measure_eq_div_smul (ν.map (· * u)) ν (s := D) (by rw [hνD]; exact one_ne_zero)
    (by rw [hνD]; exact ENNReal.one_ne_top)
  rw [h, h1, hνD]; simp
end GlobalTheory.UnipAvg
