-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.sphere_coordinate_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:12.122107+00:00
-- url     : https://prove2.me/submissions/7775cb42-e18b-4588-847a-5f0f8f334897

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


section
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
private theorem coordinateKernel_ne_top (i : Fin 4) :
    coordinateKernel i ≠ ⊤ := by
  intro h
  have hx : (WithLp.toLp 2 (fun j : Fin 4 => if j = i then (1 : Real) else 0) : V)
      ∈ coordinateKernel i := by
    rw [h]
    trivial
  change ((WithLp.toLp 2 (fun j : Fin 4 => if j = i then (1 : Real) else 0) : V) i) = 0 at hx
  simp only [PiLp.toLp_apply, ↓reduceIte] at hx
  norm_num at hx
end SoberonConvexBody.SphereGeometry
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (i : Fin 4) :
    sphereVolume (setOf fun (u : UnitSphere) => (u : V) i = 0) = 0 := by
  have hs : MeasurableSet (setOf fun (u : UnitSphere) => (u : V) i = 0) :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hk : (volume : Measure V) (coordinateKernel i : Set V) = 0 :=
    volume.addHaar_submodule (coordinateKernel i) (coordinateKernel_ne_top i)
  have hc : (volume : Measure V)
      (Ioo (0 : Real) 1 • ((Subtype.val : UnitSphere -> V) ''
        (setOf fun (u : UnitSphere) => (u : V) i = 0))) = 0 := by
    apply measure_mono_null _ hk
    rintro x ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
    change (r • (u : V)) i = 0
    change (u : V) i = 0 at hu
    simp [hu]
  unfold sphereVolume
  rw [Measure.toSphere_apply' _ hs, hc, mul_zero]
end SoberonConvexBody.SphereGeometry
