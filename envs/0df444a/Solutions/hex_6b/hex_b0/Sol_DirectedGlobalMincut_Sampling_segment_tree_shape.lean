-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.segment_tree_shape
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:50:10.445991+00:00
-- url     : https://prove2.me/submissions/0a47a4d7-8ff7-430f-b088-0027ef13fa28

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression

namespace SGT
open DirectedGlobalMincut.Sampling BasicPackArb.Main MenuPricing

theorem seg_eq (a b h : ℕ) : segTree a b h =
    if 2 ≤ b - a then (a, b, h) :: (segTree a ((a + b) / 2) (h + 1) ++ segTree ((a + b) / 2) b (h + 1))
    else [(a, b, h)] := by
  rw [segTree]

theorem seg_root (a b h : ℕ) : (a, b, h) ∈ segTree a b h := by
  rw [seg_eq]; split_ifs <;> simp

theorem seg_bounds : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    a ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ b ∧ h0 ≤ x.2.2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx
    rw [seg_eq] at hx
    split_ifs at hx with h2
    · simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · simp; omega
      · have := ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
        omega
      · have := ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
        omega
    · simp only [List.mem_singleton] at hx
      subst hx; simp; omega

theorem seg_top : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    x.2.2 = h0 → x = (a, b, h0) := by
  intro d a b h0 hd hab x hx hx0
  rw [seg_eq] at hx
  split_ifs at hx with h2
  · simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rfl
    · have := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx; omega
    · have := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx; omega
  · simpa using hx

theorem seg_disj : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    ∀ y ∈ segTree a b h0, x.2.2 = y.2.2 → x.1 < y.2.1 → y.1 < x.2.1 → x = y := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx y hy h1 h2 h3
    rw [seg_eq] at hx hy
    split_ifs at hx hy with hc
    · simp only [List.mem_cons, List.mem_append] at hx hy
      have bL := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega)
      have bR := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega)
      rcases hx with rfl | hx | hx <;> rcases hy with rfl | hy | hy
      · rfl
      · have := bL y hy; simp at h1; omega
      · have := bR y hy; simp at h1; omega
      · have := bL x hx; simp at h1; omega
      · exact ih _ (by omega) a _ _ rfl (by omega) x hx y hy h1 h2 h3
      · have := bL x hx; have := bR y hy; omega
      · have := bR x hx; simp at h1; omega
      · have := bR x hx; have := bL y hy; omega
      · exact ih _ (by omega) _ b _ rfl (by omega) x hx y hy h1 h2 h3
    · simp only [List.mem_singleton] at hx hy
      rw [hx, hy]

theorem seg_parent : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    h0 < x.2.2 → ∃ p ∈ segTree a b h0, p.2.2 + 1 = x.2.2 ∧ p.1 ≤ x.1 ∧ x.2.1 ≤ p.2.1 ∧
      (x.1 = p.1 ∨ x.2.1 = p.2.1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx hlt
    have hx' := hx
    rw [seg_eq] at hx
    split_ifs at hx with hc
    · have memL : ∀ z ∈ segTree a ((a + b) / 2) (h0 + 1), z ∈ segTree a b h0 := by
        intro z hz; rw [seg_eq, if_pos hc]; simp [hz]
      have memR : ∀ z ∈ segTree ((a + b) / 2) b (h0 + 1), z ∈ segTree a b h0 := by
        intro z hz; rw [seg_eq, if_pos hc]; simp [hz]
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · simp at hlt
      · by_cases hq : x.2.2 = h0 + 1
        · have := seg_top _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx hq
          subst this
          exact ⟨(a, b, h0), seg_root _ _ _, rfl, le_refl _, by simp; omega, Or.inl rfl⟩
        · have hb := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
          obtain ⟨p, hp, h1⟩ := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx (by omega)
          exact ⟨p, memL p hp, h1⟩
      · by_cases hq : x.2.2 = h0 + 1
        · have := seg_top _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx hq
          subst this
          exact ⟨(a, b, h0), seg_root _ _ _, rfl, by simp; omega, le_refl _, Or.inr rfl⟩
        · have hb := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
          obtain ⟨p, hp, h1⟩ := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx (by omega)
          exact ⟨p, memR p hp, h1⟩
    · simp only [List.mem_singleton] at hx
      subst hx; simp at hlt

theorem seg_depth : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    2 ^ (x.2.2 - h0) < 2 * (b - a) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx
    rw [seg_eq] at hx
    split_ifs at hx with hc
    · simp only [List.mem_cons, List.mem_append] at hx
      have key : ∀ c, 2 * c ≤ d + 1 → 1 ≤ c → ∀ j : ℕ, 2 ^ j < 2 * c →
          2 ^ (j + 1) < 2 * (b - a) := by
        intro c hc1 _ j hj
        rw [pow_succ]
        rcases Nat.eq_zero_or_pos j with rfl | hjp
        · simp; omega
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [pow_succ] at hj ⊢
          omega
      rcases hx with rfl | hx | hx
      · simp; omega
      · have hb := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
        have := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
        have e : x.2.2 - h0 = (x.2.2 - (h0 + 1)) + 1 := by omega
        rw [e]
        exact key ((a + b) / 2 - a) (by omega) (by omega) _ this
      · have hb := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
        have := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
        have e : x.2.2 - h0 = (x.2.2 - (h0 + 1)) + 1 := by omega
        rw [e]
        exact key (b - (a + b) / 2) (by omega) (by omega) _ this
    · simp only [List.mem_singleton] at hx
      subst hx; simp; omega

theorem seg_length : ∀ (d a b h0 : ℕ), b - a = d → a < b →
    (segTree a b h0).length + 1 ≤ 2 * (b - a) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab
    rw [seg_eq]
    split_ifs with hc
    · have h1 := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega)
      have h2 := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega)
      simp only [List.length_cons, List.length_append]
      omega
    · simp; omega

theorem mem_segInt {A : Type} {es : List A} {z : ℕ × ℕ × ℕ} :
    z ∈ segmentIntervals es ↔ es ≠ [] ∧ z ∈ segTree 0 es.length 0 := by
  unfold segmentIntervals; cases es <;> simp

theorem segInt_length {A : Type} (es : List A) : (segmentIntervals es).length ≤ 2 * es.length := by
  unfold segmentIntervals
  cases es with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have := seg_length _ 0 (x :: xs).length 0 rfl (by simp)
    omega

theorem edge_mem {A : Type} (es : List A) (p : ℕ × ℕ × ℕ) (i : ℕ) (h1 : p.1 ≤ i) (h2 : i < p.2.1)
    (hi : i < es.length) : es[i] ∈ intervalEdges es p := by
  unfold intervalEdges
  have hlen : i - p.1 < ((es.drop p.1).take (p.2.1 - p.1)).length := by
    simp; omega
  have : ((es.drop p.1).take (p.2.1 - p.1))[i - p.1] = es[i] := by
    simp [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← this]; exact List.getElem_mem hlen

theorem edge_of_mem {A : Type} (es : List A) (p : ℕ × ℕ × ℕ) (x : A) (hx : x ∈ intervalEdges es p) :
    ∃ i, ∃ h : i < es.length, p.1 ≤ i ∧ i < p.2.1 ∧ es[i] = x := by
  unfold intervalEdges at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  simp only [List.length_take, List.length_drop] at hk
  refine ⟨p.1 + k, by omega, by omega, by omega, ?_⟩
  simp [List.getElem_take, List.getElem_drop]

section Cover
variable {A : Type} [DecidableEq A] (es : List A) (F : Finset A)

def Good (i : ℕ) : Prop := ∃ h : i < es.length, es[i] ∈ F

theorem sub_iff {z : ℕ × ℕ × ℕ} (hz : z.2.1 ≤ es.length) :
    (intervalEdges es z).toFinset ⊆ F ↔ ∀ i, z.1 ≤ i → i < z.2.1 → Good es F i := by
  constructor
  · intro h i h1 h2
    exact ⟨by omega, h (List.mem_toFinset.2 (edge_mem es z i h1 h2 (by omega)))⟩
  · intro h x hx
    obtain ⟨i, hi, h1, h2, rfl⟩ := edge_of_mem es z x (List.mem_toFinset.1 hx)
    obtain ⟨_, hg⟩ := h i h1 h2
    exact hg

theorem segInt_bounds {z : ℕ × ℕ × ℕ} (h : z ∈ segmentIntervals es) :
    z.1 < z.2.1 ∧ z.2.1 ≤ es.length := by
  rw [mem_segInt] at h
  have hl : 0 < es.length := List.length_pos_iff.2 h.1
  have := seg_bounds _ 0 es.length 0 rfl hl z h.2
  omega

theorem segInt_disj {x y : ℕ × ℕ × ℕ} (hx : x ∈ segmentIntervals es) (hy : y ∈ segmentIntervals es)
    (h1 : x.2.2 = y.2.2) (h2 : x.1 < y.2.1) (h3 : y.1 < x.2.1) : x = y := by
  rw [mem_segInt] at hx hy
  exact seg_disj _ 0 es.length 0 rfl (List.length_pos_iff.2 hx.1) x hx.2 y hy.2 h1 h2 h3

theorem segInt_depth {x : ℕ × ℕ × ℕ} (hx : x ∈ segmentIntervals es) :
    x.2.2 ≤ Nat.log 2 es.length + 1 := by
  rw [mem_segInt] at hx
  have hl : 0 < es.length := List.length_pos_iff.2 hx.1
  have := seg_depth _ 0 es.length 0 rfl hl x hx.2
  simp only [Nat.sub_zero] at this
  have h2 : 2 ^ x.2.2 ≤ es.length * 2 := by omega
  have := Nat.le_log_of_pow_le (by norm_num) h2
  rwa [Nat.log_mul_base (by norm_num) (by omega)] at this

def Zs (β : ℕ) (s : Bool) (d : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (segmentIntervals es).toFinset.filter (fun z => z.2.2 = d + 1 ∧
    ∃ p ∈ segmentIntervals es, p.2.2 = d ∧ p.1 ≤ β ∧ β < p.2.1 ∧ p.1 ≤ z.1 ∧ z.2.1 ≤ p.2.1 ∧
      (s = true → z.1 = p.1) ∧ (s = false → z.2.1 = p.2.1))

theorem Zs_card (β : ℕ) (s : Bool) (d : ℕ) : (Zs es β s d).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z hz z' hz'
  simp only [Zs, Finset.mem_filter, List.mem_toFinset] at hz hz'
  obtain ⟨hzm, hzd, p, hp, hpd, hp1, hp2, hp3, hp4, hs1, hs2⟩ := hz
  obtain ⟨hzm', hzd', p', hp', hpd', hp1', hp2', hp3', hp4', hs1', hs2'⟩ := hz'
  have hpp : p = p' := segInt_disj es hp hp' (by omega) (by omega) (by omega)
  subst hpp
  have bz := segInt_bounds es hzm
  have bz' := segInt_bounds es hzm'
  cases s
  · have e1 := hs2 rfl; have e2 := hs2' rfl
    exact segInt_disj es hzm hzm' (by omega) (by omega) (by omega)
  · have e1 := hs1 rfl; have e2 := hs1' rfl
    exact segInt_disj es hzm hzm' (by omega) (by omega) (by omega)

def R0 : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (segmentIntervals es).toFinset.filter (fun z => z.2.2 = 0)

theorem R0_card : (R0 es).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z hz z' hz'
  simp only [R0, Finset.mem_filter, List.mem_toFinset] at hz hz'
  have h1 := mem_segInt.1 hz.1
  have h2 := mem_segInt.1 hz'.1
  have hl : 0 < es.length := List.length_pos_iff.2 h1.1
  rw [seg_top _ 0 es.length 0 rfl hl z h1.2 hz.2, seg_top _ 0 es.length 0 rfl hl z' h2.2 hz'.2]

theorem cover_card
    (hconv : ∀ i j k, i ≤ j → j ≤ k → Good es F i → Good es F k → Good es F j) :
    (intervalCover es F).card ≤ 4 * Nat.log 2 es.length + 9 := by
  classical
  by_cases hne : ∃ i, Good es F i
  swap
  · have : intervalCover es F = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      simp only [intervalCover, Finset.mem_filter, List.mem_toFinset] at hz
      have bz := segInt_bounds es hz.1
      exact hne ⟨z.1, ((sub_iff es F bz.2).1 hz.2.1) z.1 (le_refl _) bz.1⟩
    rw [this]; simp
  let Gs : Finset ℕ := (Finset.range es.length).filter (fun i => Good es F i)
  have hGs : Gs.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi.1, hi⟩⟩
  have memGs : ∀ i, i ∈ Gs ↔ Good es F i := by
    intro i
    simp only [Gs, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  set lo := Gs.min' hGs with hlo
  set hi := Gs.max' hGs + 1 with hhi
  have glo : Good es F lo := (memGs _).1 (Finset.min'_mem _ _)
  have ghi : Good es F (hi - 1) := by
    rw [hhi, Nat.add_sub_cancel]; exact (memGs _).1 (Finset.max'_mem _ _)
  have lo_le : ∀ i, Good es F i → lo ≤ i := fun i h => Finset.min'_le _ _ ((memGs _).2 h)
  have le_hi : ∀ i, Good es F i → i < hi := fun i h => by
    have := Finset.le_max' _ _ ((memGs _).2 h); omega
  let L := Nat.log 2 es.length
  have hsub : intervalCover es F ⊆ R0 es ∪ (Finset.range (L + 2)).biUnion (fun d =>
      Zs es (lo - 1) true d ∪ Zs es (lo - 1) false d ∪ Zs es hi true d ∪ Zs es hi false d) := by
    intro z hz
    have hz' := hz
    simp only [intervalCover, Finset.mem_filter, List.mem_toFinset] at hz'
    obtain ⟨hzm, hzF, hpar⟩ := hz'
    have bz := segInt_bounds es hzm
    have gz := (sub_iff es F bz.2).1 hzF
    rcases Nat.eq_zero_or_pos z.2.2 with h0 | h0
    · apply Finset.mem_union_left
      simp only [R0, Finset.mem_filter, List.mem_toFinset]; exact ⟨hzm, h0⟩
    apply Finset.mem_union_right
    have hzT := mem_segInt.1 hzm
    obtain ⟨p, hpT, hpd, hp1, hp2, hside⟩ :=
      seg_parent _ 0 es.length 0 rfl (List.length_pos_iff.2 hzT.1) z hzT.2 h0
    have hp : p ∈ segmentIntervals es := mem_segInt.2 ⟨hzT.1, hpT⟩
    have bp := segInt_bounds es hp
    have hnot := hpar p hp ⟨hpd.symm, hp1, hp2⟩
    rw [sub_iff es F bp.2] at hnot
    push Not at hnot
    obtain ⟨i, hi1, hi2, hig⟩ := hnot
    have hdp := segInt_depth es hp
    rw [Finset.mem_biUnion]
    refine ⟨p.2.2, Finset.mem_range.2 (by omega), ?_⟩
    have gz1 := gz z.1 (le_refl _) bz.1
    have gz2 := gz (z.2.1 - 1) (by omega) (by omega)
    have mkZ : ∀ β, p.1 ≤ β → β < p.2.1 →
        z ∈ Zs es β true p.2.2 ∪ Zs es β false p.2.2 := by
      intro β hb1 hb2
      rcases hside with hs | hs
      · apply Finset.mem_union_left
        simp only [Zs, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hzm, hpd.symm, p, hp, rfl, hb1, hb2, hp1, hp2, fun _ => hs, fun h => by simp at h⟩
      · apply Finset.mem_union_right
        simp only [Zs, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hzm, hpd.symm, p, hp, rfl, hb1, hb2, hp1, hp2, fun h => by simp at h, fun _ => hs⟩
    by_cases hiz : i < z.1
    · have hilo : i < lo := by
        by_contra hc
        exact hig (hconv lo i z.1 (by omega) (by omega) glo gz1)
      have := mkZ (lo - 1) (by omega) (by have := lo_le _ gz1; omega)
      rw [Finset.union_assoc, Finset.union_assoc]
      rcases Finset.mem_union.1 this with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · have hiz2 : z.2.1 ≤ i := by
        by_contra hc
        exact hig (gz i (by omega) (by omega))
      have hihi : hi ≤ i := by
        by_contra hc
        exact hig (hconv (z.2.1 - 1) i (hi - 1) (by omega) (by omega) gz2 ghi)
      have := mkZ hi (by have := le_hi _ gz2; omega) (by omega)
      rcases Finset.mem_union.1 this with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
  calc (intervalCover es F).card
      ≤ (R0 es ∪ (Finset.range (L + 2)).biUnion (fun d =>
          Zs es (lo - 1) true d ∪ Zs es (lo - 1) false d ∪ Zs es hi true d ∪ Zs es hi false d)).card :=
        Finset.card_le_card hsub
    _ ≤ (R0 es).card + ((Finset.range (L + 2)).biUnion (fun d =>
          Zs es (lo - 1) true d ∪ Zs es (lo - 1) false d ∪ Zs es hi true d ∪ Zs es hi false d)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ d ∈ Finset.range (L + 2), 4 := by
        gcongr
        · exact R0_card es
        · refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun d _ => ?_)
          refine (Finset.card_union_le _ _).trans ?_
          refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _).trans ?_
          have := Zs_card es (lo - 1) true d
          have := Zs_card es (lo - 1) false d
          have := Zs_card es hi true d
          have := Zs_card es hi false d
          omega
    _ = 4 * L + 9 := by simp; ring

end Cover

end SGT

open DirectedGlobalMincut.Sampling

theorem solution {A : Type} [DecidableEq A] (es : List A) :
    (segmentIntervals es).length ≤ 2 * es.length ∧
    (∀ z ∈ segmentIntervals es, z.1 < z.2.1 ∧ z.2.1 ≤ es.length ∧ z.2.2 ≤ Nat.log 2 es.length + 1) ∧
    (∀ x ∈ segmentIntervals es, ∀ y ∈ segmentIntervals es,
      x.2.2 = y.2.2 → x.1 < y.2.1 → y.1 < x.2.1 → x = y) := by
  refine ⟨SGT.segInt_length es, fun z hz => ?_, fun x hx y hy h1 h2 h3 => SGT.segInt_disj es hx hy h1 h2 h3⟩
  have := SGT.segInt_bounds es hz
  exact ⟨this.1, this.2, SGT.segInt_depth es hz⟩
