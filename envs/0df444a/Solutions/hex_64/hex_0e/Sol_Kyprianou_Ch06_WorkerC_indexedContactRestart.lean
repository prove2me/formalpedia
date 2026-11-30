-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.indexedContactRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:07:13.990316+00:00
-- url     : https://prove2.me/submissions/d43c4ca0-147d-41b9-a4d1-e7afe5ecf338

import Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
open Set
open scoped NNReal
set_option autoImplicit false

/-- Contact indexing restarts at a finite contact, including possible
absence of all later contacts. -/
theorem solution (C : Set NNReal)
    (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (n : Nat) (u : NNReal)
    (hu : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ (C ∩ Ioc 0 t).ncard}) = (u : WithTop NNReal))
    (hc : (C ∩ Ioc 0 u).ncard = n) (k : Nat) (hk : 0 < k) :
    let D := {r : NNReal | 0 < r ∧ u+r ∈ C}
    (∀ t : NNReal, (D ∩ Ioc 0 t).Finite) ∧
    sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n+k ≤ (C ∩ Ioc 0 t).ncard}) =
      (u : WithTop NNReal) + sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | k ≤ (D ∩ Ioc 0 t).ncard}) := by
  classical
  dsimp only
  let D : Set NNReal := {r | 0 < r ∧ u+r ∈ C}
  have hfD (t : NNReal) : (D ∩ Ioc 0 t).Finite := by
    apply ((hfin (u+t)).subset (show (fun r : NNReal => u+r) '' (D ∩ Ioc 0 t) ⊆
      C ∩ Ioc 0 (u+t) from by
        rintro _ ⟨r,hr,rfl⟩
        exact ⟨hr.1.2,lt_add_of_pos_right _ hr.2.1 |>.trans_le' zero_le,
          add_le_add_right hr.2.2 u⟩)).of_finite_image
    exact fun _ _ _ _ h => add_left_cancel h
  refine ⟨hfD,?_⟩
  let N (t : NNReal) := (C ∩ Ioc 0 t).ncard
  let M (t : NNReal) := (D ∩ Ioc 0 t).ncard
  let S : WithTop NNReal := sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n+k ≤ N t})
  let R : WithTop NNReal := sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | k ≤ M t})
  have hcount (v : NNReal) : N (u+v) = n + M v := by
    have h := Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity C hfin u v
    have he : {r : NNReal | 0 < r ∧ r ≤ v ∧ u+r ∈ C} = D ∩ Ioc 0 v := by
      ext r; simp [D,and_assoc,and_left_comm,and_comm]
    rw [hc,he] at h
    exact h
  have hbefore (t : NNReal) (ht : n+k ≤ N t) : u ≤ t := by
    have h := sInf_le (show (t : WithTop NNReal) ∈
      (fun v : NNReal => (v : WithTop NNReal)) '' {v | n ≤ N v} from
      ⟨t, (Nat.le_add_right n k).trans ht, rfl⟩)
    change sInf ((fun v : NNReal => (v : WithTop NNReal)) '' {v | n ≤ N v}) ≤ _ at h
    rw [hu] at h
    exact WithTop.coe_le_coe.mp h
  change S = (u : WithTop NNReal) + R
  by_cases hS : S = ⊤
  · have hR : R = ⊤ := by
      by_contra hr
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hr
      have h := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained D hfD k hk v hv.symm
      have hv' : n+k ≤ N (u+v) := by rw [hcount,show M v = k from h.2.2.1]
      have hle : S ≤ ((u+v : NNReal) : WithTop NNReal) := sInf_le ⟨u+v,hv',rfl⟩
      rw [hS] at hle
      exact (WithTop.not_top_le_coe _ hle).elim
    rw [hS,hR,WithTop.add_top]
  · obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hS
    have hnt : 0 < n+k := by omega
    have hAtt := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained C hfin (n+k) hnt t ht.symm
    have hut : u ≤ t := hbefore t hAtt.2.2.1.ge
    have hmt : k ≤ M (t-u) := by
      have h := hcount (t-u)
      rw [add_tsub_cancel_of_le hut,show N t = n+k from hAtt.2.2.1] at h
      omega
    have hRle : R ≤ ((t-u : NNReal) : WithTop NNReal) := sInf_le ⟨t-u,hmt,rfl⟩
    have hR : R ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hRle
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hR
    have hV := Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained D hfD k hk v hv.symm
    have hle : S ≤ ((u+v : NNReal) : WithTop NNReal) :=
      sInf_le ⟨u+v,by change n+k ≤ N (u+v); rw [hcount,show M v = k from hV.2.2.1],rfl⟩
    rw [← ht,← hv]
    rw [← ht] at hle
    rw [← hv] at hRle
    apply le_antisymm (by simpa only [WithTop.coe_add] using hle)
    have h : v ≤ t-u := WithTop.coe_le_coe.mp hRle
    have hh : u+v ≤ t := by calc
      u+v ≤ u+(t-u) := add_le_add_right h u
      _ = t := add_tsub_cancel_of_le hut
    exact_mod_cast hh
