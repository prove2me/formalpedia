-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy.exists_local_zeroFreeHomotopy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:26.36296+00:00
-- url     : https://prove2.me/submissions/3728246f-66eb-4f2a-acb0-8d1e6b8a6142

import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Definitions.hex_41.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_NegativeReferenceCoordinateMap
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_97.hex_ad.Def_NRR_PrimePolyhedron_FoxNeuwirth_ChildMapLocalHomotopy
import Theorems.hex_36.hex_74.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_exists_childMap_norm_margin
import Theorems.hex_ba.hex_37.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_exists_uniform_childMap_neighborhood
import Theorems.hex_03.hex_fd.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantCoordinateHomotopy_segment_ne_zero_of_norm_sub_lt
import Theorems.hex_cc.hex_c5.Thm_NRR_PrimeConfigurationModel_isClosed_projectedAllChildrenZeroSet


set_option autoImplicit true
open NRR
open Geometry
open scoped BigOperators
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : Real}
    (hp : Nat.Prime p) (hA : 0 < A)
    (phi : NiceMV (BodySpace K (A / (p : Real))))
    (z : BodySpace K A × SignedInterval)
    (hz : z ∈ ((orderComplexModel hp).projectedAllChildrenZeroSet hA phi)ᶜ) :
    ∃ (U : Set (BodySpace K A × SignedInterval))
      (hUout : U ⊆ ((orderComplexModel hp).projectedAllChildrenZeroSet hA phi)ᶜ),
      IsOpen U ∧ z ∈ U ∧
      ∀ (w : BodySpace K A × SignedInterval) (hw : w ∈ U),
        Nonempty (ZeroFreeHomotopy hp
          (childZeroFreeMap hp hA phi z hz)
          (childZeroFreeMap hp hA phi w (hUout hw))) := by
  obtain ⟨m, hm0, hm⟩ := exists_childMap_norm_margin hp hA phi z hz
  obtain ⟨U0, hU0open, hzU0, hclose⟩ :=
    exists_uniform_childMap_neighborhood hp hA phi z (half_pos hm0)
  let carrier := (orderComplexModel hp).projectedAllChildrenZeroSet hA phi
  let U := U0 ∩ carrierᶜ
  have hUopen : IsOpen U := hU0open.inter
    (PrimeConfigurationModel.isClosed_projectedAllChildrenZeroSet
      (orderComplexModel hp) hA phi).isOpen_compl
  have hzU : z ∈ U := ⟨hzU0, hz⟩
  let hUout : U ⊆ carrierᶜ := Set.inter_subset_right
  refine ⟨U, hUout, hUopen, hzU, ?_⟩
  intro w hw
  let hwout : w ∈ carrierᶜ := hUout hw
  refine ⟨ZeroFreeHomotopy.segment
    (childZeroFreeMap hp hA phi z hz)
    (childZeroFreeMap hp hA phi w hwout) ?_⟩
  intro x t
  exact segment_ne_zero_of_norm_sub_lt (hm x)
    (lt_trans (hclose w hw.1 x) (by linarith)) t
end NRR.FoxNeuwirthOrderComplex.EquivariantCoordinateHomotopy
