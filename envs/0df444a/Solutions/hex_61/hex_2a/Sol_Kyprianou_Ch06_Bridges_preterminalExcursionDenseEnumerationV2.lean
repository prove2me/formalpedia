-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preterminalExcursionDenseEnumerationV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:00:24.169845+00:00
-- url     : https://prove2.me/submissions/1df5d375-cc9b-4cd7-8e8c-25897ccd67b7

import Theorems.hex_d5.hex_1f.Thm_Kyprianou_Ch06_Bridges_inverseClockPlateauLevelV2
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The preterminal counting measure can be enumerated by the first occurrence
of each eligible local-time label on a countable dense time sequence. -/
theorem solution {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (q : Nat → NNReal) (hq : Dense (range q))
    (hm : Monotone (fun t => L t w)) :
    preterminalExcursionConfigurationV2 X L w =
      Measure.sum (fun n : Nat =>
        let s := L (q n) w
        if 0 < s ∧ (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
            (∀ j : Nat, j < n → L (q j) w ≠ s) then
          match indexedExcursionV2 X L s w with
          | some m => Measure.dirac (s,m)
          | none => 0
        else 0) := by
  classical
  let s (n : Nat) := L (q n) w
  let C := {a : NNReal × ExcursionMarkV2 | 0 < a.1 ∧
    (a.1 : WithTop NNReal) < totalLocalTimeV2 L w ∧
    indexedExcursionV2 X L a.1 w = some a.2}
  let N := {n : Nat | 0 < s n ∧ (s n : WithTop NNReal) < totalLocalTimeV2 L w ∧
    (∀ j : Nat, j < n → s j ≠ s n) ∧ ∃ m, indexedExcursionV2 X L (s n) w = some m}
  have hx (a : C) : ∃ n : Nat, s n = a.val.1 := by
    have hmark := a.property.2.2
    have hab : excursionInverseClockLeftV2 L a.val.1 w <
        excursionInverseClockV2 L a.val.1 w := by
      by_contra! h
      unfold indexedExcursionV2 indexedExcursionDataV2 at hmark
      simp [not_lt_of_ge h] at hmark
    obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hab.trans_le le_top))
    obtain ⟨v,hrv,hvb⟩ : ∃ v : NNReal, r < v ∧
        (v : WithTop NNReal) < excursionInverseClockV2 L a.val.1 w := by
      by_cases h : excursionInverseClockV2 L a.val.1 w = ⊤
      · exact ⟨r+1,lt_add_of_pos_right _ zero_lt_one,by rw [h]; exact WithTop.coe_lt_top (r+1)⟩
      · obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp h
        have hlt : (r : WithTop NNReal) < (b : WithTop NNReal) := by
          rw [hr,hb]
          exact hab
        obtain ⟨v,hrv,hvb⟩ := exists_between (WithTop.coe_lt_coe.mp hlt)
        exact ⟨v,hrv,by rw [← hb]; exact WithTop.coe_lt_coe.mpr hvb⟩
    obtain ⟨u,⟨n,rfl⟩,hru,huv⟩ := hq.exists_between hrv
    refine ⟨n, Bridges.inverseClockPlateauLevelV2 L w a.val.1 (q n) hm ?_ ?_⟩
    · rw [← hr]
      exact WithTop.coe_lt_coe.mpr hru
    · exact (WithTop.coe_lt_coe.mpr huv).trans hvb
  let f (n : N) : C :=
    ⟨(s n.val,Classical.choose n.property.2.2.2),
      n.property.1,n.property.2.1,Classical.choose_spec n.property.2.2.2⟩
  have hinj : Function.Injective f := by
    intro n m he
    have he' : s n.val = s m.val := congrArg (fun a : C => a.val.1) he
    apply Subtype.ext
    rcases lt_trichotomy n.val m.val with h | h | h
    · exact False.elim (m.property.2.2.1 n.val h he')
    · exact h
    · exact False.elim (n.property.2.2.1 m.val h he'.symm)
  have hsurj : Function.Surjective f := by
    intro a
    let n := Nat.find (hx a)
    have hn : s n = a.val.1 := Nat.find_spec (hx a)
    have hN : n ∈ N := by
      refine ⟨by rw [hn]; exact a.property.1,by rw [hn]; exact a.property.2.1,?_,?_⟩
      · intro j hj he
        exact Nat.find_min (hx a) hj (he.trans hn)
      · exact ⟨a.val.2,by rw [hn]; exact a.property.2.2⟩
    refine ⟨⟨n,hN⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · exact hn
    · have h := Classical.choose_spec hN.2.2.2
      have hh : indexedExcursionV2 X L (s n) w = some a.val.2 :=
        (congrArg (fun x => indexedExcursionV2 X L x w) hn).trans a.property.2.2
      exact Option.some.inj (h.symm.trans hh)
  let e : N ≃ C := Equiv.ofBijective f ⟨hinj,hsurj⟩
  ext A hA
  unfold preterminalExcursionConfigurationV2
  rw [Measure.sum_apply _ hA,Measure.sum_apply _ hA]
  change (∑' a : C, Measure.dirac a.val A) = _
  rw [← e.tsum_eq (fun a : C => Measure.dirac a.val A)]
  let R (n : Nat) : ENNReal :=
    (if 0 < s n ∧ (s n : WithTop NNReal) < totalLocalTimeV2 L w ∧
        (∀ j : Nat, j < n → s j ≠ s n) then
      match indexedExcursionV2 X L (s n) w with
      | some m => Measure.dirac (s n,m)
      | none => 0
    else 0) A
  change (∑' c : N, Measure.dirac (f c).val A) = ∑' n, R n
  have hR (n : N) : Measure.dirac (f n).val A = R n.val := by
    have hcond : 0 < s n.val ∧ (s n.val : WithTop NNReal) < totalLocalTimeV2 L w ∧
        (∀ j : Nat, j < n.val → s j ≠ s n.val) :=
      ⟨n.property.1,n.property.2.1,n.property.2.2.1⟩
    have hmark := Classical.choose_spec n.property.2.2.2
    unfold R
    rw [if_pos hcond,hmark]
  calc
    _ = ∑' n : N, R n.val := tsum_congr hR
    _ = ∑' n : Nat, N.indicator R n := by rw [tsum_subtype]
    _ = _ := by
      apply tsum_congr
      intro n
      by_cases hn : n ∈ N
      · exact Set.indicator_of_mem hn _
      · rw [Set.indicator_of_notMem hn]
        symm
        unfold R
        by_cases hc : 0 < s n ∧ (s n : WithTop NNReal) < totalLocalTimeV2 L w ∧
            (∀ j : Nat, j < n → s j ≠ s n)
        · have hnone : indexedExcursionV2 X L (s n) w = none := by
            cases h : indexedExcursionV2 X L (s n) w with
            | none => rfl
            | some m => exact False.elim (hn ⟨hc.1,hc.2.1,hc.2.2,m,h⟩)
          simp [hc, hnone]
        · rw [if_neg hc]
          simp
