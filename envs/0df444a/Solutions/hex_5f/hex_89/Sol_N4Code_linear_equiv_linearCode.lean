-- Prove2me | solution 1 for N4Code.linear_equiv_linearCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:50.335869+00:00
-- url     : https://prove2.me/submissions/eac70aa6-62a1-47e0-9a1b-6618cb4e9aa3

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (hlin : IsLinear C) (hz : count C 0 = 0) :
    let _m := count C 3 + count C 5 + count C 6
    Equivalent C (cast (congrArg Code (linear_count_sum_eq C hlin hz))
      (linearCode (count C 3) (count C 5) (count C 6))) := by
  intro m
  have hm : m = n := by
    dsimp [m]
    exact linear_count_sum_eq C hlin hz
  have htypes : ∀ t : Fin n, colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by
    intro t
    rcases hlin.1 t with h0 | h3 | h5 | h6
    · exact False.elim (by
        have hmem : t ∈ fiber C 0 := by simp [fiber, h0]
        have hpos : 0 < (fiber C 0).card := Finset.card_pos.mpr ⟨t, hmem⟩
        have hc : 0 < count C 0 := by rwa [← fiber_card_eq_count]
        omega)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr h6)
  let k := fun t : Fin n => colVal (C t)
  let f := fun t : Fin n => (Finset.univ.filter fun u : Fin n =>
    k u < k t ∨ (k u = k t ∧ u.val < t.val)).card
  have hrank3 : ∀ t : Fin n, k t = 3 → f t < count C 3 := by
    intro t ht
    have hset : (Finset.univ.filter fun u : Fin n => k u < k t ∨ (k u = k t ∧ u.val < t.val)) =
        (Finset.univ.filter fun u : Fin n => k u = 3 ∧ u.val < t.val) := by
      ext u
      constructor
      · intro hu
        rcases (Finset.mem_filter.mp hu).2 with hlt | heq
        · have hu3 : k u = 3 ∨ k u = 5 ∨ k u = 6 := htypes u
          rcases hu3 with h3 | h5 | h6
          · simp [k] at h3 hlt ht ⊢
            exfalso
            omega
          · simp [k] at h5 hlt ht ⊢
            exfalso
            omega
          · simp [k] at h6 hlt ht ⊢
            exfalso
            omega
        · exact Finset.mem_filter.mpr ⟨by simp, by simpa [ht] using heq⟩
      · intro hu
        have hk3 : k u = 3 := (Finset.mem_filter.mp hu).2.1
        exact Finset.mem_filter.mpr ⟨by simp, Or.inr ⟨by omega, (Finset.mem_filter.mp hu).2.2⟩⟩
    dsimp [f]
    rw [hset]
    have hsub : (Finset.univ.filter fun u : Fin n => k u = 3 ∧ u.val < t.val) ⊂
        (Finset.univ.filter fun u : Fin n => k u = 3) := by
      rw [Finset.ssubset_iff]
      refine ⟨t, ?_, ?_⟩
      · simp
      · intro u hu
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hA
        · exact Finset.mem_filter.mpr ⟨by simp, by simp [ht]⟩
        · exact Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hA).2.1⟩
    have hlt := Finset.card_lt_card hsub
    simpa [k, count_eq_card] using hlt
  have hrank5 : ∀ t : Fin n, k t = 5 → count C 3 ≤ f t ∧ f t < count C 3 + count C 5 := by
    intro t ht
    have hset : (Finset.univ.filter fun u : Fin n => k u < k t ∨ (k u = k t ∧ u.val < t.val)) =
        (Finset.univ.filter fun u : Fin n => k u = 3 ∨ (k u = 5 ∧ u.val < t.val)) := by
      ext u
      constructor
      · intro hu
        rcases (Finset.mem_filter.mp hu).2 with hlt | heq
        · have hu3 : k u = 3 ∨ k u = 5 ∨ k u = 6 := htypes u
          rcases hu3 with h3 | h5 | h6
          · simp [k] at h3 hlt ht ⊢
            exact Or.inl h3
          · simp [k] at h5 hlt ht ⊢
            exfalso
            omega
          · simp [k] at h6 hlt ht ⊢
            exfalso
            omega
        · exact Finset.mem_filter.mpr ⟨by simp, Or.inr (by simpa [ht] using heq)⟩
      · intro hu
        rcases (Finset.mem_filter.mp hu).2 with h3 | h5
        · exact Finset.mem_filter.mpr ⟨by simp, Or.inl (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨by simp, Or.inr ⟨by omega, h5.2⟩⟩
    dsimp [f]
    rw [hset]
    have hsplit : (Finset.univ.filter fun u : Fin n => k u = 3 ∨ (k u = 5 ∧ u.val < t.val)) =
        (Finset.univ.filter fun u : Fin n => k u = 3) ∪
          (Finset.univ.filter fun u : Fin n => k u = 5 ∧ u.val < t.val) := by
      ext u
      by_cases hu3 : k u = 3 <;> simp [Finset.mem_union, hu3]
    rw [hsplit, Finset.card_union_of_disjoint]
    · have hc3 : (Finset.univ.filter fun u : Fin n => k u = 3).card = count C 3 := by
        simp [k, count_eq_card]
      rw [hc3]
      have hsub : (Finset.univ.filter fun u : Fin n => k u = 5 ∧ u.val < t.val) ⊂
          (Finset.univ.filter fun u : Fin n => k u = 5) := by
        rw [Finset.ssubset_iff]
        refine ⟨t, ?_, ?_⟩
        · simp
        · intro u hu
          rw [Finset.mem_insert] at hu
          rcases hu with rfl | hA
          · exact Finset.mem_filter.mpr ⟨by simp, by simp [ht]⟩
          · exact Finset.mem_filter.mpr ⟨by simp, (Finset.mem_filter.mp hA).2.1⟩
      have hlt := Finset.card_lt_card hsub
      have hc5 : (Finset.univ.filter fun u : Fin n => k u = 5).card = count C 5 := by
        simp [k, count_eq_card]
      constructor
      · omega
      · rw [← hc5]
        omega
    · intro u hu huB x hx
      -- disjoint
      have hk3 : k x = 3 := (Finset.mem_filter.mp (hu hx)).2
      have hk5 : k x = 5 := (Finset.mem_filter.mp (huB hx)).2.1
      omega
  have hrank6 : ∀ t : Fin n, k t = 6 → count C 3 + count C 5 ≤ f t ∧ f t < n := by
    intro t ht
    have hset : (Finset.univ.filter fun u : Fin n => k u < k t ∨ (k u = k t ∧ u.val < t.val)) =
        (Finset.univ.filter fun u : Fin n => k u = 3 ∨ k u = 5 ∨ (k u = 6 ∧ u.val < t.val)) := by
      ext u
      constructor
      · intro hu
        rcases (Finset.mem_filter.mp hu).2 with hlt | heq
        · have hu3 : k u = 3 ∨ k u = 5 ∨ k u = 6 := htypes u
          rcases hu3 with h3 | h5 | h6
          · simp [k] at h3 hlt ht ⊢
            exact Or.inl h3
          · simp [k] at h5 hlt ht ⊢
            exact Or.inr (Or.inl h5)
          · simp [k] at h6 hlt ht ⊢
            exfalso
            omega
        · exact Finset.mem_filter.mpr ⟨by simp, Or.inr (Or.inr (by simpa [ht] using heq))⟩
      · intro hu
        rcases (Finset.mem_filter.mp hu).2 with h3 | h5 | h6
        · exact Finset.mem_filter.mpr ⟨by simp, Or.inl (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨by simp, Or.inl (by omega)⟩
        · exact Finset.mem_filter.mpr ⟨by simp, Or.inr ⟨by omega, h6.2⟩⟩
    dsimp [f]
    rw [hset]
    have hsplit : (Finset.univ.filter fun u : Fin n => k u = 3 ∨ k u = 5 ∨ (k u = 6 ∧ u.val < t.val)) =
        (Finset.univ.filter fun u : Fin n => k u = 3 ∨ k u = 5) ∪
          (Finset.univ.filter fun u : Fin n => k u = 6 ∧ u.val < t.val) := by
      ext u
      by_cases hu6 : k u = 6 <;> simp [Finset.mem_union, hu6]
    rw [hsplit, Finset.card_union_of_disjoint]
    · have hc35 : (Finset.univ.filter fun u : Fin n => k u = 3 ∨ k u = 5).card =
        count C 3 + count C 5 := by
        have hs : (Finset.univ.filter fun u : Fin n => k u = 3 ∨ k u = 5) =
            (Finset.univ.filter fun u : Fin n => k u = 3) ∪
              (Finset.univ.filter fun u : Fin n => k u = 5) := by
          ext u
          by_cases hu3 : k u = 3 <;> simp [Finset.mem_union, hu3]
        rw [hs, Finset.card_union_of_disjoint]
        · have hc3 : (Finset.univ.filter fun u : Fin n => k u = 3).card = count C 3 := by
            simp [k, count_eq_card]
          have hc5 : (Finset.univ.filter fun u : Fin n => k u = 5).card = count C 5 := by
            simp [k, count_eq_card]
          rw [hc3, hc5]
        · intro u hu huB x hx
          have hk3 : k x = 3 := (Finset.mem_filter.mp (hu hx)).2
          have hk5 : k x = 5 := (Finset.mem_filter.mp (huB hx)).2
          omega
      rw [hc35]
      constructor
      · omega
      · -- f t < n: the filter is a proper subset of univ (t excluded)
        have hsub : (Finset.univ.filter fun u : Fin n =>
            k u = 3 ∨ k u = 5 ∨ (k u = 6 ∧ u.val < t.val)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff]
          refine ⟨t, ?_, ?_⟩
          · simp [ht]
          · intro u _
            simp
        have hlt := Finset.card_lt_card hsub
        have hcard : (Finset.univ.filter fun u : Fin n =>
            k u = 3 ∨ k u = 5 ∨ (k u = 6 ∧ u.val < t.val)).card =
            count C 3 + count C 5 +
              (Finset.univ.filter fun u : Fin n => k u = 6 ∧ u.val < t.val).card := by
          rw [hsplit, Finset.card_union_of_disjoint]
          · rw [hc35]
          · intro u hu huB x hx
            have hA : k x = 3 ∨ k x = 5 := (Finset.mem_filter.mp (hu hx)).2
            have hB : k x = 6 := (Finset.mem_filter.mp (huB hx)).2.1
            rcases hA with h3 | h5 <;> omega
        rw [hcard] at hlt
        simpa using hlt
    · intro u hu huB x hx
      have hA : k x = 3 ∨ k x = 5 := (Finset.mem_filter.mp (hu hx)).2
      have hB : k x = 6 := (Finset.mem_filter.mp (huB hx)).2.1
      rcases hA with h3 | h5 <;> omega
  have hfinj : Function.Injective f := by
    intro a b hab
    by_cases hk : k a = k b
    · -- same type: the within-type ranks agree, hence the positions agree
      have hle : a.val = b.val := by
        by_contra hne
        have hlt : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne hne
        rcases hlt with habv | hbav
        · have h1 : (Finset.univ.filter fun u : Fin n =>
              k u < k a ∨ (k u = k a ∧ u.val < a.val)) ⊂
              (Finset.univ.filter fun u : Fin n =>
                k u < k b ∨ (k u = k b ∧ u.val < b.val)) := by
            rw [Finset.ssubset_iff]
            refine ⟨a, ?_, ?_⟩
            · simp
            · intro u hu
              rw [Finset.mem_insert] at hu
              rcases hu with rfl | hA
              · exact Finset.mem_filter.mpr ⟨by simp, Or.inr ⟨hk, habv⟩⟩
              · rcases (Finset.mem_filter.mp hA).2 with hltA | heqA
                · exact Finset.mem_filter.mpr ⟨by simp, Or.inl (by omega)⟩
                · exact Finset.mem_filter.mpr ⟨by simp, Or.inr ⟨by omega, by omega⟩⟩
          have hcard := Finset.card_lt_card h1
          have hab' : (Finset.univ.filter fun u : Fin n =>
              k u < k a ∨ (k u = k a ∧ u.val < a.val)).card =
              (Finset.univ.filter fun u : Fin n =>
                k u < k b ∨ (k u = k b ∧ u.val < b.val)).card := by
            simpa [f] using hab
          omega
        · have h1 : (Finset.univ.filter fun u : Fin n =>
              k u < k b ∨ (k u = k b ∧ u.val < b.val)) ⊂
              (Finset.univ.filter fun u : Fin n =>
                k u < k a ∨ (k u = k a ∧ u.val < a.val)) := by
            rw [Finset.ssubset_iff]
            refine ⟨b, ?_, ?_⟩
            · simp
            · intro u hu
              rw [Finset.mem_insert] at hu
              rcases hu with rfl | hB
              · exact Finset.mem_filter.mpr ⟨by simp, Or.inr ⟨by omega, hbav⟩⟩
              · rcases (Finset.mem_filter.mp hB).2 with hltB | heqB
                · exact Finset.mem_filter.mpr ⟨by simp, Or.inl (by omega)⟩
                · exact Finset.mem_filter.mpr ⟨by simp, Or.inr ⟨by omega, by omega⟩⟩
          have hcard := Finset.card_lt_card h1
          have hab' : (Finset.univ.filter fun u : Fin n =>
              k u < k b ∨ (k u = k b ∧ u.val < b.val)).card =
              (Finset.univ.filter fun u : Fin n =>
                k u < k a ∨ (k u = k a ∧ u.val < a.val)).card := by
            simpa [f] using hab.symm
          omega
      apply Fin.ext
      exact hle
    · -- different types: the earlier type has a strictly smaller rank
      have hka : k a = 3 ∨ k a = 5 ∨ k a = 6 := htypes a
      have hkb : k b = 3 ∨ k b = 5 ∨ k b = 6 := htypes b
      have hlt : k a < k b ∨ k b < k a := by omega
      rcases hlt with hab | hba
      · -- f a < f b
        have hfa : f a < f b := by
          rcases hka with h3 | h5 | h6
          · have hfa3 : f a < count C 3 := hrank3 a h3
            have hfb3 : count C 3 ≤ f b := by
              have : k b = 5 ∨ k b = 6 := by omega
              rcases this with h5 | h6
              · exact (hrank5 b h5).1
              · have hb6 : count C 3 + count C 5 ≤ f b := (hrank6 b h6).1
                omega
            omega
          · have hfa5 : f a < count C 3 + count C 5 := (hrank5 a h5).2
            have hfb5 : count C 3 + count C 5 ≤ f b := by
              have : k b = 6 := by omega
              exact (hrank6 b this).1
            omega
          · exfalso
            omega
        omega
      · -- f b < f a
        have hfb : f b < f a := by
          rcases hkb with h3 | h5 | h6
          · have hfb3 : f b < count C 3 := hrank3 b h3
            have hfa3 : count C 3 ≤ f a := by
              have : k a = 5 ∨ k a = 6 := by omega
              rcases this with h5 | h6
              · exact (hrank5 a h5).1
              · have ha6 : count C 3 + count C 5 ≤ f a := (hrank6 a h6).1
                omega
            omega
          · have hfb5 : f b < count C 3 + count C 5 := (hrank5 b h5).2
            have hfa5 : count C 3 + count C 5 ≤ f a := by
              have : k a = 6 := by omega
              exact (hrank6 a this).1
            omega
          · exfalso
            omega
        omega
  have hrange : ∀ t : Fin n, f t < n := by
    intro t
    have hsub : (Finset.univ.filter fun u : Fin n =>
        k u < k t ∨ (k u = k t ∧ u.val < t.val)) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff]
      refine ⟨t, ?_, ?_⟩
      · simp
      · intro u _
        simp
    have hlt := Finset.card_lt_card hsub
    simpa [f] using hlt
  let g : Fin n → Fin n := fun t => ⟨f t, hrange t⟩
  have hginj : Function.Injective g := by
    intro a b hab
    apply Fin.ext
    exact congrArg Fin.val (hfinj (by simpa [g] using congrArg Fin.val hab))
  have hbijg : Function.Bijective g := by
    exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, rfl⟩
  let p : Equiv (Fin n) (Fin n) := Equiv.ofBijective g hbijg
  refine ⟨Equiv.refl (Fin 4), p, fun _ => false, ?_⟩
  intro t
  have hkt : k t = 3 ∨ k t = 5 ∨ k t = 6 := htypes t
  have hcast : (cast (congrArg Code hm) (linearCode (count C 3) (count C 5) (count C 6))) (p t) =
      (linearCode (count C 3) (count C 5) (count C 6)) (Fin.cast hm.symm (p t)) := by
    exact cast_code_apply hm (linearCode (count C 3) (count C 5) (count C 6)) (p t)
  rw [hcast]
  have hpval : (p t).val = f t := by
    rfl
  rcases hkt with h3 | h5 | h6
  · -- type 3: rank < count 3 → col3
    have hlt : f t < count C 3 := hrank3 t h3
    have hL : (linearCode (count C 3) (count C 5) (count C 6)) (Fin.cast hm.symm (p t)) = col3 := by
      simp [linearCode, hpval, hlt]
    have hR : C t = col3 := by
      have hc : colVal (C t) = 3 := h3
      exact (colVal_eq_three_iff_col3 (C t)).mp hc
    rw [hL]
    exact hR.symm
  · -- type 5
    have hr := hrank5 t h5
    have hL : (linearCode (count C 3) (count C 5) (count C 6)) (Fin.cast hm.symm (p t)) = col5 := by
      have hge : count C 3 ≤ f t := hr.1
      have hlt : f t < count C 3 + count C 5 := hr.2
      simp [linearCode, hpval, hge, hlt]
    have hR : C t = col5 := by
      have hc : colVal (C t) = 5 := h5
      exact (colVal_eq_five_iff_col5 (C t)).mp hc
    rw [hL]
    exact hR.symm
  · -- type 6
    have hr := hrank6 t h6
    have hL : (linearCode (count C 3) (count C 5) (count C 6)) (Fin.cast hm.symm (p t)) = col6 := by
      have hge : count C 3 + count C 5 ≤ f t := hr.1
      simp [linearCode, hpval]
      by_cases h1 : f t < count C 3 <;> by_cases h2 : f t < count C 3 + count C 5 <;>
        simp [h1, h2] <;> omega
    have hR : C t = col6 := by
      have hc : colVal (C t) = 6 := h6
      exact (colVal_eq_six_iff_col6 (C t)).mp hc
    rw [hL]
    exact hR.symm
end N4Code
