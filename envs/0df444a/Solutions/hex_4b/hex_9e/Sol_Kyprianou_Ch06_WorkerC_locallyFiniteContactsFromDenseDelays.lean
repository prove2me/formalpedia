-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.locallyFiniteContactsFromDenseDelays
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T17:20:50.584911+00:00
-- url     : https://prove2.me/submissions/2b897fdd-c573-4a91-9bf4-4e5f5765f0a4

import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Every positive locally finite contact is the first contact after
one member of any dense set of strictly positive delays. -/
theorem solution (C D : Set NNReal) (hD : Dense D)
    (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (u : NNReal) (hu : 0 < u) (hC : u ∈ C) :
    ∃ a ∈ D, 0 < a ∧ a < u ∧
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | a ≤ t ∧ t ∈ C}) =
        (u : WithTop NNReal) := by
  let B := C ∩ Ioo 0 u
  have hB : B.Finite := (hfin u).subset (fun t ht => ⟨ht.1,ht.2.1,ht.2.2.le⟩)
  have huB : u ∉ B := by simp [B]
  obtain ⟨v,hvu,hv⟩ := exists_Ioc_subset_of_mem_nhds
    (hB.isClosed.isOpen_compl.mem_nhds huB) ⟨0,hu⟩
  have hne : (Ioo v u).Nonempty := nonempty_Ioo.mpr hvu
  obtain ⟨a,ha,had⟩ := hD.exists_mem_open isOpen_Ioo hne
  refine ⟨a,ha,zero_le.trans_lt had.1,had.2,?_⟩
  apply le_antisymm
  · apply sInf_le
    exact ⟨u,⟨had.2.le,hC⟩,rfl⟩
  · apply le_sInf
    rintro _ ⟨t,⟨hat,ht⟩,rfl⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! htu
    have htB : t ∈ B := ⟨ht,zero_le.trans_lt (had.1.trans_le hat),htu⟩
    exact (hv ⟨had.1.trans_le hat,htu.le⟩) htB
