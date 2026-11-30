-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedClockSampleCountThreshold
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:36:42.142947+00:00
-- url     : https://prove2.me/submissions/ee99523c-195b-40fc-b30c-049a19cb19d7

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Card
open Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

/-- The number of contacts is recovered from distinct sampled clock
values, without observing the numerical marks separately. -/
theorem solution (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) (hM : ∀ i, 0 < M i) (T : NNReal)
    (q : Nat → NNReal) (hq : ∀ j, q j ≤ T) (hq0 : q 0 = T)
    (hdense : ∀ a b : NNReal, a < b → b ≤ T →
      ∃ j : Nat, a < q j ∧ q j < b)
    (k : Nat) :
    let N := fun t : NNReal => (C ∩ Ioc 0 t).ncard
    let L := fun t : NNReal => ∑ i ∈ Finset.range (N t+1), M i
    k ≤ N T ↔ ∃ z : Fin (k+1) → Nat, Injective (fun i => L (q (z i))) := by
  classical
  dsimp only
  let N := fun t : NNReal => (C ∩ Ioc 0 t).ncard
  let L := fun t : NNReal => ∑ i ∈ Finset.range (N t+1), M i
  obtain ⟨hm,hz,_,_,hr⟩ := Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths C hfin M
  have hprefix : StrictMono (fun n : Nat => ∑ i ∈ Finset.range (n+1), M i) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [show n+1+1 = (n+1).succ by rfl,Finset.sum_range_succ (n := n+1)]
    exact lt_add_of_pos_right _ (hM (n+1))
  have hreach (n : Nat) (hn : n ≤ N T) : ∃ t ≤ T, N t = n := by
    by_cases hn0 : n = 0
    · exact ⟨0,zero_le,hz.trans hn0.symm⟩
    let u := sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ N t})
    have hle : u ≤ (T : WithTop NNReal) := sInf_le ⟨T,hn,rfl⟩
    have hfin' : u ≠ ⊤ := ne_of_lt (hle.trans_lt (WithTop.coe_lt_top T))
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hfin'
    have htT : t ≤ T := WithTop.coe_le_coe.mp (ht.trans_le hle)
    have h := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained C hfin
      n (Nat.pos_of_ne_zero hn0) t ht.symm
    exact ⟨t,htT,h.2.2.1⟩
  have hsample (n : Nat) (hn : n ≤ N T) : ∃ j, N (q j) = n := by
    obtain ⟨t,ht,hnt⟩ := hreach n hn
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have hN : {v : NNReal | N v = N t} ∈ nhdsWithin t (Ici t) :=
        (hr t).mono (fun _ h => h.1)
      obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
      obtain ⟨b,htb,hb⟩ := exists_Ico_subset_of_mem_nhds hV ⟨t+1,by simp⟩
      obtain ⟨j,htq,hqb⟩ := hdense t (min b T) (lt_min htb hlt) (min_le_right _ _)
      exact ⟨j,(hsub ⟨hb ⟨htq.le,hqb.trans_le (min_le_left _ _)⟩,htq.le⟩).trans hnt⟩
    · exact ⟨0,by rw [hq0,hnt]⟩
  constructor
  · intro hk
    choose z hz' using fun i : Fin (k+1) => hsample i.val ((Nat.le_of_lt_succ i.isLt).trans hk)
    refine ⟨z,?_⟩
    intro i j hij
    apply Fin.ext
    have h := hprefix.injective hij
    change N (q (z i)) = N (q (z j)) at h
    rw [hz' i,hz' j] at h
    exact h
  · rintro ⟨z,hz'⟩
    let f : Fin (k+1) → Fin (N T+1) := fun i =>
      ⟨N (q (z i)),Nat.lt_succ_of_le (hm (hq (z i)))⟩
    have hf : Injective f := by
      intro i j hij
      apply hz'
      have hh := congrArg Fin.val hij
      change N (q (z i)) = N (q (z j)) at hh
      change (∑ i' ∈ Finset.range (N (q (z i))+1), M i') =
        ∑ i' ∈ Finset.range (N (q (z j))+1), M i'
      rw [hh]
    have hc := Fintype.card_le_of_injective f hf
    simpa using hc
