-- Prove2me | solution 1 for AnholcerEtAl2026.prefix_interlacing
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:18:10.695897+00:00
-- url     : https://prove2.me/submissions/6a98ba9a-19ff-488c-91ef-0e28d959c344

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib.Order.Interval.Finset.Fin
namespace AnholcerEtAl2026

open Finset

private theorem mem_turns {n : ℕ} {w : List (Fin n)} {a : Fin n} {t : Fin w.length} :
    t ∈ turnsOf w a ↔ w.get t = a := by
  simp [turnsOf]

private def ranked {α : Type*} [LinearOrder α] (s : Finset α) (r : Fin s.card) : α :=
  (s.orderIsoOfFin rfl r).val

private theorem ranked_mem {α : Type*} [LinearOrder α] (s : Finset α) (r : Fin s.card) :
    ranked s r ∈ s := (s.orderIsoOfFin rfl r).property

private theorem ranked_strictMono {α : Type*} [LinearOrder α] (s : Finset α) :
    StrictMono (ranked s) := fun _ _ h => (s.orderIsoOfFin rfl).strictMono h

private theorem ranked_card_lt {α : Type*} [LinearOrder α] (s : Finset α) (r : Fin s.card) :
    (s.filter (· < ranked s r)).card = r.val := by
  let f : Fin s.card ↪ α := ⟨ranked s, (ranked_strictMono s).injective⟩
  have heq : (Iio r).map f = s.filter (· < ranked s r) := by
    ext t
    simp only [mem_map, mem_Iio, mem_filter]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨ranked_mem s k, ranked_strictMono s hk⟩
    · rintro ⟨ht, htr⟩
      let k := (s.orderIsoOfFin rfl).symm ⟨t, ht⟩
      have hkt : ranked s k = t := congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)
      exact ⟨k, (ranked_strictMono s).lt_iff_lt.mp (hkt ▸ htr), hkt⟩
  rw [← heq, card_map, Fin.card_Iio]

private theorem ranked_card_le {α : Type*} [LinearOrder α] (s : Finset α) (r : Fin s.card) :
    (s.filter (· ≤ ranked s r)).card = r.val + 1 := by
  have heq : s.filter (· ≤ ranked s r) = insert (ranked s r) (s.filter (· < ranked s r)) := by
    ext t
    simp only [mem_filter, mem_insert, le_iff_lt_or_eq]
    constructor
    · rintro ⟨ht, h | h⟩
      · exact Or.inr ⟨ht, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨ht, h⟩)
      · exact ⟨ranked_mem s r, Or.inr rfl⟩
      · exact ⟨ht, Or.inl h⟩
  rw [heq, card_insert_of_notMem (by simp), ranked_card_lt]

private theorem ranked_lt_of_lt_card_filter {α : Type*} [LinearOrder α] {s : Finset α}
    {r : Fin s.card} {t : α} (h : r.val < (s.filter (· < t)).card) : ranked s r < t := by
  by_contra! htr
  have hsub : s.filter (· < t) ⊆ s.filter (· < ranked s r) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans_le htr⟩
  exact (Nat.not_lt_of_ge (ranked_card_lt s r ▸ card_le_card hsub)) h

private theorem rank_pair {n : ℕ} {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : Interlaced G w) {i j : Fin n} (hij : G.Adj i j) {r : ℕ}
    (hr : r + 1 < (turnsOf w j).card) :
    ∃ hi : r < (turnsOf w i).card,
      ranked (turnsOf w i) ⟨r, hi⟩ < ranked (turnsOf w j) ⟨r, by omega⟩ := by
  let t := ranked (turnsOf w j) ⟨r, by omega⟩
  let s := ranked (turnsOf w j) ⟨r + 1, hr⟩
  have hts : t < s := ranked_strictMono _ (by exact Nat.lt_succ_self r)
  have h := hw i j hij t (mem_turns.mp (ranked_mem _ _))
    ⟨s, hts, mem_turns.mp (ranked_mem _ _)⟩
  change ( (turnsOf w j).filter (· ≤ ranked (turnsOf w j) _)).card ≤ _ at h
  rw [ranked_card_le] at h
  change r + 1 ≤ ((turnsOf w i).filter (· < t)).card at h
  have hfilter := card_le_card (filter_subset (· < t) (turnsOf w i))
  refine ⟨by omega, ?_⟩
  change ranked (turnsOf w i) _ < t
  apply ranked_lt_of_lt_card_filter
  change r < ((turnsOf w i).filter (· < t)).card
  omega

private theorem sum_ranked {α : Type*} [LinearOrder α] (s : Finset α) (f : α → ℝ) :
    ∑ r : Fin s.card, f (ranked s r) = ∑ t ∈ s, f t := by
  apply sum_bij (fun r _ => ranked s r)
  · exact fun r _ => ranked_mem s r
  · exact fun _ _ _ _ h => (ranked_strictMono s).injective h
  · intro t ht
    exact ⟨(s.orderIsoOfFin rfl).symm ⟨t, ht⟩, mem_univ _,
      congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)⟩
  · intros
    rfl

private theorem additive_of_interlaced {n : ℕ} {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : Interlaced G w) : UniversalAdditive G w := by
  intro v hv pick hp i j hij g hg
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hg
  let R := (turnsOf w j).erase t
  let P := turnsOf w i
  let Q := turnsOf w j
  have hcard : R.card = Q.card - 1 := card_erase_of_mem ht
  have hR (r : Fin R.card) : r.val + 1 < Q.card := by have := r.isLt; omega
  -- Match each retained turn with the turn of the same rank in the observer's bundle.
  let matchTurn (r : Fin R.card) : Fin w.length :=
    ranked P ⟨r.val, (rank_pair hw hij (hR r)).choose⟩
  have hm (r : Fin R.card) : matchTurn r ∈ P := ranked_mem _ _
  have hmi : Function.Injective matchTurn := by
    intro a b hab
    apply Fin.ext
    exact congrArg (fun k : Fin P.card => k.val) ((ranked_strictMono P).injective hab)
  have hbefore (r : Fin R.card) : matchTurn r < ranked R r := by
    have hpair := (rank_pair hw hij (hR r)).choose_spec
    apply hpair.trans_le
    -- Erasing a turn can only move the turn at a given rank later.
    by_contra! h
    have hsub : R.filter (· ≤ ranked R r) ⊆ Q.filter (· < ranked Q ⟨r, by have := hR r; omega⟩) := by
      intro x hx
      obtain ⟨hx, hxr⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_erase.mp hx).2, hxr.trans_lt h⟩
    have hc := card_le_card hsub
    rw [ranked_card_le, ranked_card_lt] at hc
    change r.val + 1 ≤ r.val at hc
    omega
  have himage : Q.image pick \ {pick t} = R.image pick := by
    ext x
    simp only [mem_sdiff, mem_singleton, mem_image, R, mem_erase]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hst⟩
      exact ⟨s, ⟨fun h => hst (congrArg pick h), hs⟩, rfl⟩
    · rintro ⟨s, ⟨hst, hs⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, fun h => hst (hp.1 h)⟩
  rw [himage, sum_image hp.1.injOn, sum_image hp.1.injOn, ← sum_ranked R]
  calc
    ∑ r : Fin R.card, v i (pick (ranked R r)) ≤ ∑ r : Fin R.card, v i (pick (matchTurn r)) := by
      apply sum_le_sum
      intro r _
      have hs := hp.2 (matchTurn r) (pick (ranked R r))
        (fun s h => fun he => (h.trans (hbefore r)).ne (hp.1 he))
      simpa only [mem_turns.mp (hm r)] using hs
    _ = ∑ x ∈ univ.image matchTurn, v i (pick x) :=
      (sum_image (f := fun x => v i (pick x)) hmi.injOn).symm
    _ ≤ ∑ x ∈ P, v i (pick x) :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨r, _, rfl⟩ := mem_image.mp hx
        exact hm r) (fun x _ _ => hv i (pick x))

private theorem sum_cut {α : Type*} [LinearOrder α] (s : Finset α) (t : α) :
    (∑ x ∈ s, if x ≤ t then (1 : ℝ) else 0) = ((s.filter (· ≤ t)).card : ℝ) := by
  rw [← sum_filter]
  simp

private theorem interlaced_of_additive {n : ℕ} {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : UniversalAdditive G w) : Interlaced G w := by
  intro i j hij t ht hnext
  obtain ⟨s, hts, hs⟩ := hnext
  -- Identity picking is sincere for the shared cutoff valuation.
  let v (_ : Fin n) (g : Fin w.length) : ℝ := if g ≤ t then 1 else 0
  have hv : ∀ a g, 0 ≤ v a g := by
    intro a g
    dsimp [v]
    split_ifs <;> norm_num
  have hp : IsSincereRun w v id := by
    refine ⟨Function.injective_id, ?_⟩
    intro p g hg
    have hpg : p ≤ g := le_of_not_gt (fun h => hg g h rfl)
    change (if g ≤ t then (1 : ℝ) else 0) ≤ if p ≤ t then 1 else 0
    by_cases h : p ≤ t
    · simp only [if_pos h]
      split_ifs <;> norm_num
    · have h' : ¬g ≤ t := fun he => h (hpg.trans he)
      simp [h, h']
  have h := hw v hv id hp i j hij s (by simpa using (mem_turns.mpr hs : s ∈ turnsOf w j))
  simp only [image_id, sdiff_singleton_eq_erase, v, sum_cut] at h
  have hleft : ((turnsOf w j).erase s).filter (· ≤ t) = (turnsOf w j).filter (· ≤ t) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · exact fun hx => ⟨hx.1.2, hx.2⟩
    · exact fun hx => ⟨⟨fun he => (not_le_of_gt hts) (he ▸ hx.2), hx.1⟩, hx.2⟩
  have hright : (turnsOf w i).filter (· ≤ t) = (turnsOf w i).filter (· < t) := by
    ext x
    simp only [mem_filter]
    refine and_congr_right fun hx => ⟨fun hle => lt_of_le_of_ne hle ?_, le_of_lt⟩
    intro he
    exact hij.ne ((mem_turns.mp (he ▸ hx)).symm.trans ht)
  rw [hleft, hright] at h
  exact_mod_cast h

private theorem additive_iff_interlaced {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)) :
    UniversalAdditive G w ↔ Interlaced G w :=
  ⟨interlaced_of_additive, additive_of_interlaced⟩

private theorem no_adjacent_repeats {n : ℕ} {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : Interlaced G w) {i j : Fin n} (hij : G.Adj i j)
    (hi : 1 < (turnsOf w i).card) (hj : 1 < (turnsOf w j).card) : False := by
  obtain ⟨_, h₁⟩ := rank_pair hw hij hj
  obtain ⟨_, h₂⟩ := rank_pair hw hij.symm hi
  exact (lt_asymm h₁ h₂)

private theorem interlaced_length_le {n : ℕ} {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : Interlaced G w) (hne : ∀ v, ∃ u, G.Adj v u) : w.length ≤ n + G.indepNum := by
  have htwo (j : Fin n) : (turnsOf w j).card ≤ 2 := by
    by_contra! hj
    obtain ⟨i, hji⟩ := hne j
    obtain ⟨hi, _⟩ := rank_pair hw hji.symm hj
    exact no_adjacent_repeats hw hji (by omega) hi
  let I : Finset (Fin n) := univ.filter fun a => 1 < (turnsOf w a).card
  have hI : G.IsIndepSet (I : Set (Fin n)) := by
    intro i hi j hj _ hij
    exact no_adjacent_repeats hw hij (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hsum : w.length = ∑ a : Fin n, (turnsOf w a).card := by
    simpa only [card_univ, Fintype.card_fin, turnsOf] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset (Fin w.length)))
        (t := univ) (f := w.get) (fun _ _ => mem_univ _))
  have hindicator : (∑ a : Fin n, if 1 < (turnsOf w a).card then (1 : ℕ) else 0) = I.card := by
    rw [← sum_filter]
    simp [I]
  calc
    w.length = ∑ a : Fin n, (turnsOf w a).card := hsum
    _ ≤ ∑ a : Fin n, (1 + if 1 < (turnsOf w a).card then 1 else 0) := by
      apply sum_le_sum
      intro a _
      have ha := htwo a
      split_ifs <;> omega
    _ = n + I.card := by rw [sum_add_distrib, hindicator]; simp
    _ ≤ n + G.indepNum := Nat.add_le_add_left hI.card_le_indepNum n

private theorem interlaced_of_nodup {n : ℕ} {G : SimpleGraph (Fin n)} {w : List (Fin n)}
    (hw : w.Nodup) : Interlaced G w := by
  intro i j hij t ht hnext
  obtain ⟨s, hts, hs⟩ := hnext
  exact (hts.ne (hw.injective_get (ht.trans hs.symm))).elim

private theorem get_left {α : Type*} {a b : List α} (t : Fin (a ++ b).length)
    (ht : t.val < a.length) : (a ++ b).get t = a.get ⟨t.val, ht⟩ :=
  List.getElem_append_left ht

private theorem get_right {α : Type*} {a b : List α} (t : Fin (a ++ b).length)
    (ht : a.length ≤ t.val) :
    (a ++ b).get t = b.get ⟨t.val - a.length, by have := t.isLt; simp only [List.length_append] at this; omega⟩ :=
  List.getElem_append_right ht

private theorem interlaced_independent_word {n : ℕ} {G : SimpleGraph (Fin n)}
    {I : Finset (Fin n)} (hI : G.IsIndepSet (I : Set (Fin n))) :
    ∃ w : List (Fin n), w.length = n + I.card ∧ Interlaced G w := by
  let A := (univ \ I).sort (· ≤ ·)
  let B := I.sort (· ≤ ·)
  let AB := A ++ B
  let w := AB ++ B
  have hA (a : Fin n) : a ∈ A ↔ a ∉ I := by simp [A, mem_sort]
  have hB (a : Fin n) : a ∈ B ↔ a ∈ I := by simp [B, mem_sort]
  have hAn : A.Nodup := sort_nodup _ _
  have hBn : B.Nodup := sort_nodup _ _
  have hABn : AB.Nodup := hAn.append hBn (List.disjoint_left.mpr fun a ha hb =>
    (hA a).mp ha ((hB a).mp hb))
  refine ⟨w, ?_, ?_⟩
  · simp only [w, AB, A, B, List.length_append, length_sort, card_sdiff_of_subset (subset_univ I),
      card_univ, Fintype.card_fin]
    have hcard := card_le_card (subset_univ I)
    rw [card_univ, Fintype.card_fin] at hcard
    omega
  intro i j hij t ht hnext
  obtain ⟨s, hts, hs⟩ := hnext
  have hts' : t.val < s.val := hts
  -- Two equal turns straddle the boundary between the two nodup lists AB and B.
  have htAB : t.val < AB.length := by
    by_contra! htAB
    have hsAB : AB.length ≤ s.val := by omega
    rw [get_right t htAB] at ht
    rw [get_right s hsAB] at hs
    have he := hBn.injective_get (ht.trans hs.symm)
    have he' := congrArg (fun k : Fin B.length => k.val) he
    change t.val - AB.length = s.val - AB.length at he'
    omega
  have hsAB : AB.length ≤ s.val := by
    by_contra! hsAB
    have he := hABn.injective_get ((get_left t htAB).symm.trans
      (ht.trans (hs.symm.trans (get_left s hsAB))))
    exact hts.ne (Fin.ext (congrArg (fun k : Fin AB.length => k.val) he))
  have hjI : j ∈ I := by
    rw [get_right s hsAB] at hs
    exact (hB j).mp (hs ▸ List.getElem_mem _)
  have hiA : i ∈ A := (hA i).mpr fun hiI => hI hiI hjI hij.ne hij
  have hAt : A.length ≤ t.val := by
    by_contra! hAt
    have hjA : j ∈ A := by
      rw [get_left t htAB, get_left (a := A) (b := B) _ hAt] at ht
      exact ht ▸ List.getElem_mem _
    exact (hA j).mp hjA hjI
  have hjcard : ((turnsOf w j).filter (· ≤ t)).card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨hx, hxt⟩ := mem_filter.mp hx
    obtain ⟨hy, hyt⟩ := mem_filter.mp hy
    have hxAB : x.val < AB.length := lt_of_le_of_lt hxt htAB
    have hyAB : y.val < AB.length := lt_of_le_of_lt hyt htAB
    have he := hABn.injective_get ((get_left x hxAB).symm.trans
      ((mem_turns.mp hx).trans ((mem_turns.mp hy).symm.trans (get_left y hyAB))))
    exact Fin.ext (congrArg (fun k : Fin AB.length => k.val) he)
  obtain ⟨p, hp, hpi⟩ := List.getElem_of_mem hiA
  have hpAB : p < AB.length := by simp [AB]; omega
  let q : Fin w.length := ⟨p, by simp [w]; omega⟩
  have hq : w.get q = i := by
    rw [get_left q hpAB, get_left (a := A) (b := B) _ hp]
    exact hpi
  have hqi : 1 ≤ ((turnsOf w i).filter (· < t)).card := by
    apply card_pos.mpr
    exact ⟨q, mem_filter.mpr ⟨mem_turns.mpr hq, show p < t.val from hp.trans_le hAt⟩⟩
  exact hjcard.trans hqi

theorem _root_.solution {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∀ w : List (Fin n), UniversalAdditive G w ↔ Interlaced G w) ∧
    ((∀ v, ∃ u, G.Adj v u) → ∀ m, (∃ w : List (Fin n), w.length = m ∧ UniversalAdditive G w) ↔
      m ≤ n + G.indepNum) := by
  refine ⟨additive_iff_interlaced G, ?_⟩
  intro hne m
  constructor
  · rintro ⟨w, rfl, hw⟩
    exact interlaced_length_le (interlaced_of_additive hw) hne
  · intro hm
    by_cases hmn : m ≤ n
    · obtain ⟨I, _, hI⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hmn)
      exact ⟨I.sort (· ≤ ·), (length_sort _).trans hI,
        additive_of_interlaced (interlaced_of_nodup (sort_nodup _ _))⟩
    · obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
      obtain ⟨I, hIS, hIc⟩ := exists_subset_card_eq (s := S) (n := m - n) (by rw [hS.card_eq]; omega)
      obtain ⟨w, hwlen, hw⟩ := interlaced_independent_word (hS.isIndepSet.mono (coe_subset.mpr hIS))
      exact ⟨w, by omega, additive_of_interlaced hw⟩

end AnholcerEtAl2026
