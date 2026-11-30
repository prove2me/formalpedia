-- Prove2me | solution 1 for HsVirial.hardSphere_nbc_region_real_volume_le_of_separatedBlockMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:18.435799+00:00
-- url     : https://prove2.me/submissions/382036d1-4da5-4405-b0d4-6833420c97b5

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_af.hex_38.Thm_HsVirial_hardSphereSeparatedBlockProductRegion_volume
import Theorems.hex_67.hex_00.Thm_HsVirial_measurableSet_hardSphereSeparatedBlockProductRegion
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {k m q : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (φ : HardSphereConfiguration k 3 →
      ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3)))
    (hφ : MeasurePreserving φ
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3))))
    (hsubset : nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T ⊆
      φ ⁻¹' hardSphereSeparatedBlockProductRegion m q) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by
  have hball : (volume : Measure (HSPosition 3))
      (ball (0 : HSPosition 3) 1) < ∞ := measure_ball_lt_top
  have hballPair : (volume : Measure (HSPosition 3 × HSPosition 3))
      (ball (0 : HSPosition 3) 1 ×ˢ ball (0 : HSPosition 3) 1) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hball hball
  have hsep : (volume : Measure (HSPosition 3 × HSPosition 3))
      hardSphereSeparatedPairRegion < ∞ := by
    apply lt_of_le_of_lt
      (measure_mono (by
        intro p hp
        exact ⟨hp.1, hp.2.1⟩))
      hballPair
  have hsepProduct : (volume : Measure
      (Fin m → (HSPosition 3 × HSPosition 3)))
        (hardSphereSeparatedPairProductRegion m) < ∞ := by
    rw [show hardSphereSeparatedPairProductRegion m =
        Set.univ.pi (fun _ : Fin m => hardSphereSeparatedPairRegion) by
      ext x
      simp [hardSphereSeparatedPairProductRegion], volume_pi_pi]
    exact ENNReal.prod_lt_top (fun _ _ => hsep)
  have hballProduct : (volume : Measure (Fin q → HSPosition 3))
      (hardSphereProductBallRegion q) < ∞ := by
    rw [show hardSphereProductBallRegion q =
        Set.univ.pi (fun _ : Fin q => ball (0 : HSPosition 3) 1) by
      ext x
      simp [hardSphereProductBallRegion], volume_pi_pi]
    exact ENNReal.prod_lt_top (fun _ _ => hball)
  have htarget : (volume : Measure
      ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3)))
        (hardSphereSeparatedBlockProductRegion m q) < ∞ := by
    rw [hardSphereSeparatedBlockProductRegion, Measure.volume_eq_prod,
      Measure.prod_prod]
    exact ENNReal.mul_lt_top hsepProduct hballProduct
  have hpreimage : (volume : Measure (HardSphereConfiguration k 3))
      (φ ⁻¹' hardSphereSeparatedBlockProductRegion m q) =
      (volume : Measure
          ((Fin m → (HSPosition 3 × HSPosition 3)) ×
            (Fin q → HSPosition 3)))
          (hardSphereSeparatedBlockProductRegion m q) := by
    calc
      (volume : Measure (HardSphereConfiguration k 3))
          (φ ⁻¹' hardSphereSeparatedBlockProductRegion m q) =
        (Measure.map φ (volume : Measure (HardSphereConfiguration k 3)))
          (hardSphereSeparatedBlockProductRegion m q) := by
        rw [Measure.map_apply hφ.measurable
          (measurableSet_hardSphereSeparatedBlockProductRegion m q)]
      _ = (volume : Measure
          ((Fin m → (HSPosition 3 × HSPosition 3)) ×
            (Fin q → HSPosition 3)))
          (hardSphereSeparatedBlockProductRegion m q) := by
        rw [hφ.map_eq]
  have hpreimage_ne_top : (volume : Measure (HardSphereConfiguration k 3))
      (φ ⁻¹' hardSphereSeparatedBlockProductRegion m q) ≠ ∞ := by
    rw [hpreimage]
    exact htarget.ne
  calc
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      (volume : Measure (HardSphereConfiguration k 3)).real
        (φ ⁻¹' hardSphereSeparatedBlockProductRegion m q) := by
      exact ENNReal.toReal_mono hpreimage_ne_top (measure_mono hsubset)
    _ = (volume : Measure
          ((Fin m → (HSPosition 3 × HSPosition 3)) ×
            (Fin q → HSPosition 3))).real
        (hardSphereSeparatedBlockProductRegion m q) := by
      exact congrArg ENNReal.toReal hpreimage
    _ = ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q :=
      hardSphereSeparatedBlockProductRegion_volume m q
end HsVirial
