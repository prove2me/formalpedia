-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedInverseContactAndResidual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:39:20.959517+00:00
-- url     : https://prove2.me/submissions/7ab2f070-69c3-49ff-9ce6-fe98e580400f

import Theorems.hex_8c.hex_13.Thm_Kyprianou_Ch06_WorkerC_markedInverseCountThreshold
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- At a finite inverse level, the shifted clock consists of the unused
part of the current mark followed by the subsequent complete marks. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal) (w : Omega)
    (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal)
    (hL : ∀ t, L t w = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i)
    (s u : NNReal) (n : Nat)
    (hlo : (∑ i ∈ Finset.range n, M i) ≤ s)
    (hhi : s < ∑ i ∈ Finset.range (n+1), M i)
    (hu : inverseLocalTime L s w = (u : WithTop NNReal)) :
    (n = 0 ∧ u = 0 ∨ 0 < n ∧ 0 < u ∧ u ∈ C) ∧
    (C ∩ Ioc 0 u).ncard = n ∧
    ∀ v : NNReal,
      L (u+v) w - s =
        ((∑ i ∈ Finset.range (n+1), M i)-s) +
        ∑ j ∈ Finset.range ({r : NNReal | 0 < r ∧ r ≤ v ∧ u+r ∈ C}).ncard,
          M (n+1+j) := by
  have hT := Kyprianou.Ch06.WorkerC.markedInverseCountThreshold L w
    (fun t => (C ∩ Ioc 0 t).ncard) M hL s n hlo hhi
  rw [hu] at hT
  have hbase : (n = 0 ∧ u = 0 ∨ 0 < n ∧ 0 < u ∧ u ∈ C) ∧
      (C ∩ Ioc 0 u).ncard = n := by
    by_cases hn : n = 0
    · subst n
      have hle : (u : WithTop NNReal) ≤ (0 : WithTop NNReal) := by
        rw [hT]
        exact sInf_le ⟨0, Nat.zero_le _, rfl⟩
      have h0 : u = 0 := le_antisymm (WithTop.coe_le_coe.mp hle) zero_le
      subst u
      exact ⟨Or.inl ⟨rfl,rfl⟩,by simp⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero hn
      obtain ⟨hu0,huC,hN,_⟩ :=
        Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained C hfin n hn' u hT.symm
      exact ⟨Or.inr ⟨hn',hu0,huC⟩,hN⟩
  refine ⟨hbase.1,hbase.2,?_⟩
  intro v
  let k := ({r : NNReal | 0 < r ∧ r ≤ v ∧ u+r ∈ C}).ncard
  have hcount := Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity C hfin u v
  rw [hbase.2] at hcount
  change (C ∩ Ioc 0 (u+v)).ncard = n+k at hcount
  rw [hL,hcount,show n+k+1 = n+1+k by omega,Finset.sum_range_add]
  change ((∑ i ∈ Finset.range (n+1), M i) +
    (∑ j ∈ Finset.range k, M (n+1+j))) - s = _
  exact (tsub_add_eq_add_tsub hhi.le).symm
