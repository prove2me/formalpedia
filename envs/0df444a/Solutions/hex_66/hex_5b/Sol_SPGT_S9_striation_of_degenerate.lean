-- Prove2me | solution 1 for SPGT.S9.striation_of_degenerate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:13:54.695639+00:00
-- url     : https://prove2.me/submissions/5f9a5df5-b94d-40de-a2f8-ab230bf2ecda

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9b_interior_iff {W : Type*} (p : List W) (hnd : p.Nodup) (hl : 2 ≤ p.length) (a b : W)
    (ha : p.head? = some a) (hb : p.getLast? = some b) (z : W) :
    z ∈ p.tail.dropLast ↔ z ∈ p ∧ z ≠ a ∧ z ≠ b := by
  rcases p with _ | ⟨x, t⟩
  · simp at hl
  · simp only [List.head?_cons, Option.some.injEq] at ha
    subst ha
    have ht : t ≠ [] := by rintro rfl; simp at hl
    obtain ⟨t', y, rfl⟩ : ∃ t' y, t = t' ++ [y] := by
      rcases List.eq_nil_or_concat t with h | ⟨t', y, h⟩
      · exact absurd h ht
      · exact ⟨t', y, by simpa using h⟩
    have hy : y = b := by
      rw [← List.cons_append, List.getLast?_append] at hb; simpa using hb
    subst hy
    simp only [List.tail_cons, List.dropLast_concat]
    have hnd' := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    simp only [List.mem_append, List.mem_singleton, not_or] at hnd'
    obtain ⟨⟨hxt, hxy⟩, -, -, hdis⟩ := hnd'
    simp only [List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
    constructor
    · intro hz
      refine ⟨Or.inr (Or.inl hz), fun h => hxt (h ▸ hz), fun h => ?_⟩
      exact hdis z hz y (by simp) h
    · rintro ⟨h1 | h1 | h1, h2, h3⟩
      · exact absurd h1 h2
      · exact h1
      · exact absurd h1 h3
theorem S9b_tel_cons_cons {W : Type*} (x y : W) (r : List W) :
    trackEdgeList (x :: y :: r) = s(x, y) :: trackEdgeList (y :: r) := by
  simp [trackEdgeList]
theorem S9b_mem_tel {W : Type*} :
    ∀ (p : List W) (t : ℕ) (a b : W), p[t]? = some a → p[t + 1]? = some b →
      s(a, b) ∈ trackEdgeList p
  | [], t, a, b, h, _ => by simp at h
  | [x], t, a, b, _, h => by simp at h
  | x :: y :: r, 0, a, b, h1, h2 => by
      simp at h1 h2; subst h1; subst h2; rw [S9b_tel_cons_cons]; simp
  | x :: y :: r, t + 1, a, b, h1, h2 => by
      rw [S9b_tel_cons_cons]
      exact List.mem_cons_of_mem _ (S9b_mem_tel (y :: r) t a b (by simpa using h1) (by simpa using h2))
theorem S9b_of_mem_tel {W : Type*} :
    ∀ (p : List W) (e : Sym2 W), e ∈ trackEdgeList p →
      ∃ t a b, p[t]? = some a ∧ p[t + 1]? = some b ∧ e = s(a, b)
  | [], e, h => by simp [trackEdgeList] at h
  | [x], e, h => by simp [trackEdgeList] at h
  | x :: y :: r, e, h => by
      rw [S9b_tel_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨0, x, y, by simp, by simp, h⟩
      · obtain ⟨t, a, b, h1, h2, h3⟩ := S9b_of_mem_tel (y :: r) e h
        exact ⟨t + 1, a, b, by simpa using h1, by simpa using h2, h3⟩
theorem S9b_chain_adj {V : Type*} (H : SimpleGraph V) (p : List V) (hc : p.IsChain H.Adj)
    (t : ℕ) (a b : V) (h1 : p[t]? = some a) (h2 : p[t + 1]? = some b) : H.Adj a b := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at h2; simp at h2
  have := List.isChain_iff_getElem.mp hc t ht
  rw [List.getElem?_eq_getElem (by omega)] at h1
  rw [List.getElem?_eq_getElem ht] at h2
  simp only [Option.some.injEq] at h1 h2
  rwa [← h1, ← h2]
theorem S9b_rev_idx {W : Type*} (p : List W) (t : ℕ) (a b : W) (h1 : p.reverse[t]? = some a)
    (h2 : p.reverse[t + 1]? = some b) :
    ∃ t', p[t']? = some b ∧ p[t' + 1]? = some a := by
  have ht : t + 1 < p.length := by
    by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at h2; simp at h2
  rw [List.getElem?_reverse (by omega)] at h1
  rw [List.getElem?_reverse ht] at h2
  refine ⟨p.length - 1 - (t + 1), h2, ?_⟩
  have : p.length - 1 - (t + 1) + 1 = p.length - 1 - t := by omega
  rw [this]; exact h1
theorem S9b_len2 {W : Type*} (p : List W) (a b : W) (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hab : a ≠ b) : 2 ≤ p.length := by
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem S9b_len2' {W : Type*} (p : List W) (a b : W) (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hab : a ≠ b) : 2 ≤ p.length := by
  rcases p with _ | ⟨x, _ | ⟨y, r⟩⟩
  · simp at ha
  · simp at ha hb; exact absurd (ha.symm.trans hb) hab
  · simp
theorem S9s_lg_adj {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : H.lineGraph ↪g G)
    (x y : H.edgeSet) : G.Adj (e x) (e y) ↔ x ≠ y ∧ ∃ v, v ∈ (x : Sym2 W) ∧ v ∈ (y : Sym2 W) := by
  rw [e.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists]
section
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
noncomputable def S9s_ed (H : SimpleGraph W) (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) : H.edgeSet :=
  if h : t + 1 < L then ⟨s(pf t, pf (t + 1)), hadj t h⟩ else ⟨s(pf 0, pf 1), hadj 0 (by omega)⟩
theorem S9s_ed_val (pf : ℕ → W) (L : ℕ) (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1)))
    (hL : 2 ≤ L) (t : ℕ) (ht : t + 1 < L) :
    ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) = s(pf t, pf (t + 1)) := by
  simp [S9s_ed, ht]
theorem S9s_ed_adj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L) :
    G.Adj (e (S9s_ed H pf L hadj hL t)) (e (S9s_ed H pf L hadj hL t')) ↔ (t + 1 = t' ∨ t' + 1 = t) := by
  rw [S9s_lg_adj]
  have hv : ∀ v, v ∈ ((S9s_ed H pf L hadj hL t : H.edgeSet) : Sym2 W) ∧
      v ∈ ((S9s_ed H pf L hadj hL t' : H.edgeSet) : Sym2 W) ↔
      (v = pf t ∨ v = pf (t + 1)) ∧ (v = pf t' ∨ v = pf (t' + 1)) := by
    intro v; rw [S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht']; simp
  simp only [hv]
  have hI := fun a b (ha : a < L) (hb : b < L) => (hinj a b ha hb)
  constructor
  · rintro ⟨hne, v, h1 | h1, h2 | h2⟩ <;> subst h1
    · exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        hI t t' (by omega) (by omega) h2]) hne
    · have := hI t (t' + 1) (by omega) (by omega) h2; omega
    · have := hI (t + 1) t' (by omega) (by omega) h2; omega
    · have := hI (t + 1) (t' + 1) (by omega) (by omega) h2
      exact absurd (by rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht',
        show t = t' by omega]) hne
  · rintro (h | h)
    · refine ⟨fun hh => ?_, pf (t + 1), Or.inr rfl, Or.inl (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
      rcases this with h3 | h3
      · have := hI t t' (by omega) (by omega) h3; omega
      · have := hI t (t' + 1) (by omega) (by omega) h3; omega
    · refine ⟨fun hh => ?_, pf t, Or.inl rfl, Or.inr (by rw [h])⟩
      rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at hh
      have := congrArg (fun s => pf t' ∈ s) hh
      simp only [Sym2.mem_iff, true_or, eq_iff_iff, iff_true] at this
      rcases this with h3 | h3
      · have := hI t' t (by omega) (by omega) h3; omega
      · have := hI t' (t + 1) (by omega) (by omega) h3; omega
theorem S9s_ed_inj (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (t t' : ℕ)
    (ht : t + 1 < L) (ht' : t' + 1 < L)
    (h : e (S9s_ed H pf L hadj hL t) = e (S9s_ed H pf L hadj hL t')) : t = t' := by
  have h2 := e.injective h
  rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht, S9s_ed_val _ _ _ _ _ ht'] at h2
  have := congrArg (fun s => pf t ∈ s) h2
  simp only [Sym2.mem_iff, true_or, eq_iff_iff, true_iff] at this
  rcases this with h3 | h3
  · exact hinj t t' (by omega) (by omega) h3
  · have h4 := hinj t (t' + 1) (by omega) (by omega) h3
    subst h4
    have := congrArg (fun s => pf (t' + 1 + 1) ∈ s) h2
    simp only [Sym2.mem_iff, or_true, eq_iff_iff, true_iff] at this
    rcases this with h5 | h5
    · have := hinj _ _ (by omega) (by omega) h5; omega
    · have := hinj _ _ (by omega) (by omega) h5; omega
theorem S9s_induced_adj {p : List V} (hp : IsInducedPath G p) (j : ℕ) (hj : j + 1 < p.length) :
    G.Adj p[j] p[j + 1] := by
  have := (hp.2.2 ⟨j, by omega⟩ ⟨j + 1, hj⟩).mpr (Or.inl rfl)
  simpa using this
theorem S9s_strip (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (hL3 : 3 ≤ L)
    (hodd : Odd L) :
    IsStrip G {e (S9s_ed H pf L hadj hL 0)}
      {v | ∃ t, 1 ≤ t ∧ t + 2 < L ∧ v = e (S9s_ed H pf L hadj hL t)}
      {e (S9s_ed H pf L hadj hL (L - 2))} ∧
    (∀ q, IsRung G {e (S9s_ed H pf L hadj hL 0)}
      {v | ∃ t, 1 ≤ t ∧ t + 2 < L ∧ v = e (S9s_ed H pf L hadj hL t)}
      {e (S9s_ed H pf L hadj hL (L - 2))} q → Odd (q.length - 1)) := by
  set g : ℕ → V := fun t => e (S9s_ed H pf L hadj hL t) with hg
  have gadj : ∀ t t', t + 1 < L → t' + 1 < L → (G.Adj (g t) (g t') ↔ (t + 1 = t' ∨ t' + 1 = t)) :=
    fun t t' ht ht' => S9s_ed_adj e pf L hinj hadj hL t t' ht ht'
  have ginj : ∀ t t', t + 1 < L → t' + 1 < L → g t = g t' → t = t' :=
    fun t t' ht ht' h => S9s_ed_inj e pf L hinj hadj hL t t' ht ht' h
  have hmemS : ∀ v, v ∈ ({g 0} : Set V) ∪ {v | ∃ t, 1 ≤ t ∧ t + 2 < L ∧ v = g t} ∪ {g (L - 2)} →
      ∃ t, t + 1 < L ∧ v = g t := by
    rintro v ((h | ⟨t, h1, h2, rfl⟩) | h)
    · exact ⟨0, by omega, h⟩
    · exact ⟨t, by omega, rfl⟩
    · exact ⟨L - 2, by omega, h⟩
  let r : List V := (List.range (L - 1)).map g
  have hrlen : r.length = L - 1 := by simp [r]
  have hrget : ∀ i (hi : i < r.length), r[i] = g i := by intro i hi; simp [r]
  have hrind : IsInducedPath G r := by
    refine ⟨by simp [r]; omega, ?_, ?_⟩
    · apply List.Nodup.map_on _ List.nodup_range
      intro x hx y hy h
      simp only [List.mem_range] at hx hy
      exact ginj x y (by omega) (by omega) h
    · intro i j
      simp only [List.get_eq_getElem]
      rw [hrget, hrget]
      exact gadj i j (by omega) (by omega)
  have hrhead : r.head? = some (g 0) := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hrget]
  have hrlast : r.getLast? = some (g (L - 2)) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hrget]
    simp only [hrlen, Option.some.injEq]; congr 1
  have hrrung : IsRung G {g 0} {v | ∃ t, 1 ≤ t ∧ t + 2 < L ∧ v = g t} {g (L - 2)} r := by
    refine ⟨hrind, g 0, g (L - 2), hrhead, hrlast, ?_, ?_, ?_⟩
    · intro v _; simp
    · intro v _; simp
    · intro v hv h1 h2
      simp only [r, List.mem_map, List.mem_range] at hv
      obtain ⟨t, ht, rfl⟩ := hv
      refine ⟨t, ?_, ?_, rfl⟩
      · by_contra h; exact h1 (by rw [show t = 0 by omega])
      · by_contra h; exact h2 (by rw [show t = L - 2 by omega])
  refine ⟨⟨?_, ?_, ?_, by simp, by simp, ?_⟩, ?_⟩
  · rw [Set.disjoint_singleton]; intro h; have := ginj 0 (L - 2) (by omega) (by omega) h; omega
  · rw [Set.disjoint_singleton_left]; rintro ⟨t, h1, h2, h3⟩
    have := ginj 0 t (by omega) (by omega) h3; omega
  · rw [Set.disjoint_singleton_left]; rintro ⟨t, h1, h2, h3⟩
    have := ginj (L - 2) t (by omega) (by omega) h3; omega
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := hmemS v (by
      rcases hv with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h))
    exact ⟨r, hrrung, List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩⟩
  · rintro q ⟨hq, a, b, hqa, hqb, hA, hB, hC⟩
    have hqmem : ∀ v ∈ q, ∃ t, t + 1 < L ∧ v = g t := by
      intro v hv
      apply hmemS
      by_cases h1 : v = a
      · exact Or.inl (Or.inl ((hA v hv).mpr h1))
      by_cases h2 : v = b
      · exact Or.inr ((hB v hv).mpr h2)
      exact Or.inl (Or.inr (hC v hv h1 h2))
    have ha : a = g 0 := (hA a (List.mem_of_mem_head? hqa)).mpr rfl
    have hb : b = g (L - 2) := (hB b (List.mem_of_getLast? hqb)).mpr rfl
    have hpar : ∀ j (hj : j < q.length), ∃ t, t + 1 < L ∧ q[j] = g t ∧ t % 2 = j % 2 := by
      intro j
      induction j with
      | zero =>
        intro hj
        refine ⟨0, by omega, ?_, rfl⟩
        rw [← ha]; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at hqa
        exact Option.some.inj hqa
      | succ j ih =>
        intro hj
        obtain ⟨t, ht, hqt, hpt⟩ := ih (by omega)
        obtain ⟨t', ht', hqt'⟩ := hqmem _ (List.getElem_mem hj)
        have hadjq := S9s_induced_adj hq j hj
        rw [hqt, hqt'] at hadjq
        rcases (gadj t t' ht ht').mp hadjq with h | h
        · exact ⟨t', ht', hqt', by omega⟩
        · exact ⟨t', ht', hqt', by omega⟩
    have hqne : q ≠ [] := hq.1
    have hlpos : 0 < q.length := List.length_pos_of_ne_nil hqne
    obtain ⟨t, ht, hqt, hpt⟩ := hpar (q.length - 1) (by omega)
    have hlast : q[q.length - 1] = g (L - 2) := by
      rw [← hb]; rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hqb
      exact Option.some.inj hqb
    have := ginj t (L - 2) ht (by omega) (hqt.symm.trans hlast)
    obtain ⟨k, hk⟩ := hodd
    rw [Nat.odd_iff]; omega
theorem S9s_antistrip [DecidableEq V] (G : SimpleGraph V) (x y : V) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    IsStrip Gᶜ {x} ∅ {y} ∧ (∀ q, IsRung Gᶜ {x} ∅ {y} q → Odd (q.length - 1)) := by
  have hc : Gᶜ.Adj x y := ⟨hxy, hn⟩
  have hind : IsInducedPath Gᶜ [x, y] := by
    refine ⟨by simp, by simp [hxy], ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hc, hc.symm]
  have hrung : IsRung Gᶜ {x} ∅ {y} [x, y] := by
    refine ⟨hind, x, y, rfl, rfl, ?_, ?_, ?_⟩
    · intro v hv; simp at hv ⊢
    · intro v hv; simp at hv ⊢
    · intro v hv h1 h2; simp at hv; rcases hv with rfl | rfl <;> simp_all
  refine ⟨⟨by simpa using hxy, by simp, by simp, by simp, by simp, ?_⟩, ?_⟩
  · intro v hv
    exact ⟨[x, y], hrung, by simp at hv; rcases hv with (rfl | rfl) | h <;> simp_all⟩
  · rintro q ⟨hq, a, b, hqa, hqb, hA, hB, hC⟩
    have hsub : ∀ v ∈ q, v = x ∨ v = y := by
      intro v hv
      by_cases h1 : v = a
      · left; simpa using (hA v hv).mpr h1
      by_cases h2 : v = b
      · right; simpa using (hB v hv).mpr h2
      exact absurd (hC v hv h1 h2) (by simp)
    have ha : a = x := by simpa using (hA a (List.mem_of_mem_head? hqa)).mpr rfl
    have hb : b = y := by simpa using (hB b (List.mem_of_getLast? hqb)).mpr rfl
    have hl2 : 2 ≤ q.length := S9b_len2' q a b hqa hqb (by rw [ha, hb]; exact hxy)
    have hle : q.length ≤ 2 := by
      have : q.toFinset ⊆ {x, y} := by
        intro v hv; rw [List.mem_toFinset] at hv; simp [hsub v hv]
      have h1 := Finset.card_le_card this
      rw [List.toFinset_card_of_nodup hq.2.1] at h1
      exact h1.trans (Finset.card_le_two)
    rw [show q.length - 1 = 1 by omega]; exact odd_one
theorem S9s_mem (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (v : V)
    (hv : v ∈ ({e (S9s_ed H pf L hadj hL 0)} : Set V) ∪
      {v | ∃ t, 1 ≤ t ∧ t + 2 < L ∧ v = e (S9s_ed H pf L hadj hL t)} ∪
      {e (S9s_ed H pf L hadj hL (L - 2))}) :
    ∃ t, t + 1 < L ∧ v = e (S9s_ed H pf L hadj hL t) := by
  rcases hv with (h | ⟨t, h1, h2, rfl⟩) | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨t, by omega, rfl⟩
  · exact ⟨L - 2, by omega, h⟩
theorem S9s_notmem (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (E : H.edgeSet) (β : W)
    (hβE : β ∈ (E : Sym2 W)) (hβ : ∀ t, t < L → pf t ≠ β) (t : ℕ) (ht : t + 1 < L) :
    e E ≠ e (S9s_ed H pf L hadj hL t) := by
  intro h
  have h2 := e.injective h
  rw [Subtype.ext_iff, S9s_ed_val _ _ _ _ _ ht] at h2
  rw [h2, Sym2.mem_iff] at hβE
  rcases hβE with h3 | h3
  · exact hβ t (by omega) h3.symm
  · exact hβ (t + 1) ht h3.symm
theorem S9s_par (e : H.lineGraph ↪g G) (pf : ℕ → W) (L : ℕ)
    (hinj : ∀ t t', t < L → t' < L → pf t = pf t' → t = t')
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) (hL : 2 ≤ L) (hL3 : 3 ≤ L)
    (Ex Ey : H.edgeSet) (β δ : W) (hEx : (Ex : Sym2 W) = s(pf 0, β))
    (hEy : (Ey : Sym2 W) = s(pf (L - 1), δ)) (hβ : ∀ t, t < L → pf t ≠ β)
    (hδ : ∀ t, t < L → pf t ≠ δ) :
    IsParallel G {e (S9s_ed H pf L hadj hL 0)}
      {v | ∃ t, 1 ≤ t ∧ t + 2 < L ∧ v = e (S9s_ed H pf L hadj hL t)}
      {e (S9s_ed H pf L hadj hL (L - 2))} {e Ex} ∅ {e Ey} := by
  have hval := fun t (ht : t + 1 < L) => S9s_ed_val pf L hadj hL t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u rfl v hv
    simp only [Set.union_empty, Set.mem_singleton_iff] at hv; subst hv
    rw [S9s_lg_adj]
    refine ⟨fun h => S9s_notmem e pf L hadj hL Ex β (by rw [hEx]; simp) hβ 0 (by omega) (congrArg e h.symm),
      pf 0, by rw [hval 0 (by omega)]; simp, by rw [hEx]; simp⟩
  · rintro u rfl v hv
    simp only [Set.union_empty, Set.mem_singleton_iff] at hv; subst hv
    rw [S9s_lg_adj]
    refine ⟨fun h => S9s_notmem e pf L hadj hL Ey δ (by rw [hEy]; simp) hδ (L - 2) (by omega) (congrArg e h.symm),
      pf (L - 1), by rw [hval (L - 2) (by omega)]; simp [show L - 2 + 1 = L - 1 by omega],
      by rw [hEy]; simp⟩
  · rintro u rfl v hv
    obtain ⟨t, ht, rfl, ht1⟩ : ∃ t, t + 1 < L ∧ v = e (S9s_ed H pf L hadj hL t) ∧ 1 ≤ t := by
      rcases hv with h | ⟨t, h1, h2, rfl⟩
      · exact ⟨L - 2, by omega, h, by omega⟩
      · exact ⟨t, by omega, rfl, h1⟩
    rw [S9s_lg_adj, hEx, hval t ht]
    rintro ⟨-, w, hw1, hw2⟩
    simp only [Sym2.mem_iff] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · have := hinj 0 t (by omega) (by omega) h; omega
    · have := hinj 0 (t + 1) (by omega) (by omega) h; omega
    · exact hβ t (by omega) h.symm
    · exact hβ (t + 1) ht h.symm
  · rintro u rfl v hv
    obtain ⟨t, ht, rfl, ht1⟩ : ∃ t, t + 1 < L ∧ v = e (S9s_ed H pf L hadj hL t) ∧ t + 2 < L := by
      rcases hv with h | ⟨t, h1, h2, rfl⟩
      · exact ⟨0, by omega, h, by omega⟩
      · exact ⟨t, by omega, rfl, h2⟩
    rw [S9s_lg_adj, hEy, hval t ht]
    rintro ⟨-, w, hw1, hw2⟩
    simp only [Sym2.mem_iff] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · have := hinj (L - 1) t (by omega) (by omega) h; omega
    · have := hinj (L - 1) (t + 1) (by omega) (by omega) h; omega
    · exact hδ t (by omega) h.symm
    · exact hδ (t + 1) ht h.symm
end
theorem S9d_branch_range {W' U : Type*} (J : SimpleGraph W') (H : SimpleGraph U) (φ : W' → U)
    (P : W' → W' → List U) (hS : IsSubdivisionVia J H φ P) (z : U) (hz : IsBranchVertex H z) :
    z ∈ Set.range φ := by
  classical
  obtain ⟨hinj, htr, hdisj, hcov, hedge⟩ := hS
  by_contra hzr
  rcases hcov z with h | ⟨u, v, huv, hzp⟩
  · exact hzr h
  have hp := htr u v huv
  have hl : 2 ≤ (P u v).length :=
    S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hinj h))
  have hzint : z ∈ (P u v).tail.dropLast :=
    (S9b_interior_iff _ hp.1.2.1 hl (φ u) (φ v) hp.2.1 hp.2.2.1 z).mpr
      ⟨hzp, fun h => hzr ⟨u, h.symm⟩, fun h => hzr ⟨v, h.symm⟩⟩
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hzp
  have hidx : ∀ t, (P u v)[t]? = some z → t = i := by
    intro t ht
    obtain ⟨ht', hpt⟩ := List.getElem?_eq_some_iff.mp ht
    exact (hp.1.2.1.getElem_inj_iff).mp (hpt.trans hpi.symm)
  have hnb : ∀ w, H.Adj z w → (P u v)[i + 1]? = some w ∨ (P u v)[i - 1]? = some w ∧ 1 ≤ i := by
    intro w hzw
    obtain ⟨u', v', huv', hm⟩ := hedge z w hzw
    obtain ⟨t, x, y, h1, h2, hxy⟩ := S9b_of_mem_tel _ _ hm
    have hzp' : z ∈ P u' v' := by
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact List.mem_of_getElem? h1
      · exact List.mem_of_getElem? h2
    have hsame : s(u, v) = s(u', v') := by
      by_contra hne; exact hdisj u v u' v' huv huv' hne z hzint hzp'
    have hcons : ∃ t, ((P u v)[t]? = some z ∧ (P u v)[t + 1]? = some w) ∨
        ((P u v)[t]? = some w ∧ (P u v)[t + 1]? = some z) := by
      rcases Sym2.eq_iff.mp hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨t, ?_⟩
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · rw [(htr u v huv).2.2.2.1] at h1 h2
        obtain ⟨t', h1', h2'⟩ := S9b_rev_idx _ t x y h1 h2
        refine ⟨t', ?_⟩
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨h1', h2'⟩
        · exact Or.inl ⟨h1', h2'⟩
    obtain ⟨t, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hcons
    · left; rw [← hidx t h1]; exact h2
    · right; have := hidx (t + 1) h2; subst this; exact ⟨by simpa using h1, by omega⟩
  obtain ⟨s, hs3, hsadj⟩ := hz
  have hsub : s.image some ⊆ ({(P u v)[i + 1]?, (P u v)[i - 1]?} : Finset (Option U)) := by
    intro o ho
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ho
    rcases hnb w (hsadj w hw) with h | ⟨h, -⟩
    · rw [h]; simp
    · rw [h]; simp
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Option.some_injective _)] at h1
  have h2 := Finset.card_le_two (a := (P u v)[i + 1]?) (b := (P u v)[i - 1]?)
  omega
theorem S9d_assemble {V W : Type*} [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (e : H.lineGraph ↪g G)
    (pf : ℕ → W) (Lp : ℕ) (hinjp : ∀ t t', t < Lp → t' < Lp → pf t = pf t' → t = t')
    (hadjp : ∀ t, t + 1 < Lp → H.Adj (pf t) (pf (t + 1))) (hLp : 2 ≤ Lp) (hLp3 : 3 ≤ Lp)
    (hoddp : Odd Lp)
    (qf : ℕ → W) (Lq : ℕ) (hinjq : ∀ t t', t < Lq → t' < Lq → qf t = qf t' → t = t')
    (hadjq : ∀ t, t + 1 < Lq → H.Adj (qf t) (qf (t + 1))) (hLq : 2 ≤ Lq) (hLq3 : 3 ≤ Lq)
    (hoddq : Odd Lq)
    (a b c d : W) (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d)
    (hp0 : pf 0 = a) (hpL : pf (Lp - 1) = c) (hq0 : qf 0 = b) (hqL : qf (Lq - 1) = d)
    (hpb : ∀ t, t < Lp → pf t ≠ b) (hpd : ∀ t, t < Lp → pf t ≠ d)
    (hqa : ∀ t, t < Lq → qf t ≠ a) (hqc : ∀ t, t < Lq → qf t ≠ c)
    (hpq : ∀ t t', t < Lp → t' < Lq → pf t ≠ qf t') :
    ∃ L : Striation V, IsStriation G L := by
  have hab' := hab.ne; have hbc' := hbc.ne; have hcd' := hcd.ne; have hda' := hda.ne
  let Eab : H.edgeSet := ⟨s(a, b), hab⟩
  let Ebc : H.edgeSet := ⟨s(b, c), hbc⟩
  let Ecd : H.edgeSet := ⟨s(c, d), hcd⟩
  let Eda : H.edgeSet := ⟨s(d, a), hda⟩
  have hS1 := S9s_strip e pf Lp hinjp hadjp hLp hLp3 hoddp
  have hS2 := S9s_strip e qf Lq hinjq hadjq hLq hLq3 hoddq
  have hsh : ∀ (x y : H.edgeSet) (v : W), x ≠ y → v ∈ (x : Sym2 W) → v ∈ (y : Sym2 W) →
      G.Adj (e x) (e y) := fun x y v hne h1 h2 => (S9s_lg_adj e x y).mpr ⟨hne, v, h1, h2⟩
  have hne : ∀ (x y : H.edgeSet), (x : Sym2 W) ≠ (y : Sym2 W) → e x ≠ e y :=
    fun x y h h' => h (congrArg Subtype.val (e.injective h'))
  have hne' : ∀ (x y : H.edgeSet), (x : Sym2 W) ≠ (y : Sym2 W) → x ≠ y :=
    fun x y h h' => h (congrArg Subtype.val h')
  have hnadj : ∀ (x y : H.edgeSet), (∀ v, v ∈ (x : Sym2 W) → v ∉ (y : Sym2 W)) → ¬ G.Adj (e x) (e y) := by
    intro x y h h'
    obtain ⟨-, v, h1, h2⟩ := (S9s_lg_adj e x y).mp h'
    exact h v h1 h2
  have hT1 := S9s_antistrip G (e Eab) (e Ecd)
    (hne _ _ (by simp [Eab, Ecd, Sym2.eq_iff]; tauto))
    (hnadj _ _ (by simp [Eab, Ecd]; tauto))
  have hT2 := S9s_antistrip G (e Eda) (e Ebc)
    (hne _ _ (by simp [Eda, Ebc, Sym2.eq_iff]; tauto))
    (hnadj _ _ (by simp [Eda, Ebc]; tauto))
  have hP11 := S9s_par e pf Lp hinjp hadjp hLp hLp3 Eab Ecd b d
    (by simp [Eab, hp0]) (by simp [Ecd, hpL]) hpb hpd
  have hP12 := S9s_par e pf Lp hinjp hadjp hLp hLp3 Eda Ebc d b
    (by simp [Eda, hp0, Sym2.eq_swap]) (by simp [Ebc, hpL, Sym2.eq_swap]) hpd hpb
  have hP21 := S9s_par e qf Lq hinjq hadjq hLq hLq3 Eab Ecd a c
    (by simp [Eab, hq0, Sym2.eq_swap]) (by simp [Ecd, hqL, Sym2.eq_swap]) hqa hqc
  have hP22 := S9s_par e qf Lq hinjq hadjq hLq hLq3 Ebc Eda c a
    (by simp [Ebc, hq0]) (by simp [Eda, hqL]) hqc hqa
  have hmp := fun v hv => S9s_mem e pf Lp hadjp hLp v hv
  have hmq := fun v hv => S9s_mem e qf Lq hadjq hLq v hv
  have hvalp := fun t (ht : t + 1 < Lp) => S9s_ed_val pf Lp hadjp hLp t ht
  have hvalq := fun t (ht : t + 1 < Lq) => S9s_ed_val qf Lq hadjq hLq t ht
  have hpqv : ∀ t t', t + 1 < Lp → t' + 1 < Lq → ∀ v,
      v ∈ ((S9s_ed H pf Lp hadjp hLp t : H.edgeSet) : Sym2 W) →
      v ∉ ((S9s_ed H qf Lq hadjq hLq t' : H.edgeSet) : Sym2 W) := by
    intro t t' ht ht' v h1 h2
    rw [hvalp t ht, Sym2.mem_iff] at h1
    rw [hvalq t' ht', Sym2.mem_iff] at h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h
    · exact hpq t t' (by omega) (by omega) h
    · exact hpq t (t' + 1) (by omega) (by omega) h
    · exact hpq (t + 1) t' (by omega) (by omega) h
    · exact hpq (t + 1) (t' + 1) (by omega) (by omega) h
  have nmp : ∀ (E : H.edgeSet) (β : W), β ∈ (E : Sym2 W) → (∀ t, t < Lp → pf t ≠ β) →
      ∀ v, v ∈ ({e (S9s_ed H pf Lp hadjp hLp 0)} : Set V) ∪
        {v | ∃ t, 1 ≤ t ∧ t + 2 < Lp ∧ v = e (S9s_ed H pf Lp hadjp hLp t)} ∪
        {e (S9s_ed H pf Lp hadjp hLp (Lp - 2))} → v ≠ e E := by
    intro E β hβ hβp v hv
    obtain ⟨t, ht, rfl⟩ := hmp v hv
    exact (S9s_notmem e pf Lp hadjp hLp E β hβ hβp t ht).symm
  have nmq : ∀ (E : H.edgeSet) (β : W), β ∈ (E : Sym2 W) → (∀ t, t < Lq → qf t ≠ β) →
      ∀ v, v ∈ ({e (S9s_ed H qf Lq hadjq hLq 0)} : Set V) ∪
        {v | ∃ t, 1 ≤ t ∧ t + 2 < Lq ∧ v = e (S9s_ed H qf Lq hadjq hLq t)} ∪
        {e (S9s_ed H qf Lq hadjq hLq (Lq - 2))} → v ≠ e E := by
    intro E β hβ hβp v hv
    obtain ⟨t, ht, rfl⟩ := hmq v hv
    exact (S9s_notmem e qf Lq hadjq hLq E β hβ hβp t ht).symm
  refine ⟨⟨2, 2, ![{e (S9s_ed H pf Lp hadjp hLp 0)}, {e (S9s_ed H qf Lq hadjq hLq 0)}],
    ![{v | ∃ t, 1 ≤ t ∧ t + 2 < Lp ∧ v = e (S9s_ed H pf Lp hadjp hLp t)},
      {v | ∃ t, 1 ≤ t ∧ t + 2 < Lq ∧ v = e (S9s_ed H qf Lq hadjq hLq t)}],
    ![{e (S9s_ed H pf Lp hadjp hLp (Lp - 2))}, {e (S9s_ed H qf Lq hadjq hLq (Lq - 2))}],
    ![{e Eab}, {e Eda}], ![∅, ∅], ![{e Ecd}, {e Ebc}]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, le_refl _, le_refl _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hS1.1
    · exact hS2.1
  · intro j; fin_cases j
    · exact hT1.1
    · exact hT2.1
  · intro i i' hii'
    fin_cases i <;> fin_cases i' <;> simp at hii' <;>
      simp only [Striation.stripVerts] <;> rw [Set.disjoint_left]
    · intro v hv hv'
      obtain ⟨t, ht, rfl⟩ := hmp v hv
      obtain ⟨t', ht', h⟩ := hmq _ hv'
      have := congrArg Subtype.val (e.injective h)
      exact hpqv t t' ht ht' (pf t) (by rw [hvalp t ht]; simp) (by rw [← this, hvalp t ht]; simp)
    · intro v hv hv'
      obtain ⟨t, ht, rfl⟩ := hmq v hv
      obtain ⟨t', ht', h⟩ := hmp _ hv'
      have := congrArg Subtype.val (e.injective h)
      exact hpqv t' t ht' ht (pf t') (by rw [hvalp t' ht']; simp) (by rw [this, hvalp t' ht']; simp)
  · intro j j' hjj'
    fin_cases j <;> fin_cases j' <;> simp at hjj' <;>
      simp only [Striation.antistripVerts] <;> rw [Set.disjoint_left]
    · intro v hv hv'
      simp at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h | h <;>
        exact hne _ _ (by simp [Eab, Ebc, Ecd, Eda, Sym2.eq_iff]; tauto) h
    · intro v hv hv'
      simp at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h | h <;>
        exact hne _ _ (by simp [Eab, Ebc, Ecd, Eda, Sym2.eq_iff]; tauto) h
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Striation.stripVerts, Striation.antistripVerts] <;> rw [Set.disjoint_left] <;>
      intro v hv hv' <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons, Set.union_empty, Set.mem_union,
        Set.mem_singleton_iff] at hv'
    · rcases hv' with rfl | rfl
      · exact nmp Eab b (by simp [Eab]) hpb _ hv rfl
      · exact nmp Ecd d (by simp [Ecd]) hpd _ hv rfl
    · rcases hv' with rfl | rfl
      · exact nmp Eda d (by simp [Eda]) hpd _ hv rfl
      · exact nmp Ebc b (by simp [Ebc]) hpb _ hv rfl
    · rcases hv' with rfl | rfl
      · exact nmq Eab a (by simp [Eab]) hqa _ hv rfl
      · exact nmq Ecd c (by simp [Ecd]) hqc _ hv rfl
    · rcases hv' with rfl | rfl
      · exact nmq Eda a (by simp [Eda]) hqa _ hv rfl
      · exact nmq Ebc c (by simp [Ebc]) hqc _ hv rfl
  · intro i; fin_cases i
    · exact hS1.2
    · exact hS2.2
  · intro j; fin_cases j
    · exact hT1.2
    · exact hT2.2
  · intro i i' hii'
    fin_cases i <;> fin_cases i' <;> simp at hii' <;> simp only [Striation.stripVerts]
    · intro u hu v hv
      obtain ⟨t, ht, rfl⟩ := hmp u hu
      obtain ⟨t', ht', rfl⟩ := hmq v hv
      exact hnadj _ _ (hpqv t t' ht ht')
    · intro u hu v hv
      obtain ⟨t, ht, rfl⟩ := hmq u hu
      obtain ⟨t', ht', rfl⟩ := hmp v hv
      exact hnadj _ _ (fun w h1 h2 => hpqv t' t ht' ht w h2 h1)
  · intro j j' hjj'
    fin_cases j <;> fin_cases j' <;> simp at hjj' <;> simp only [Striation.antistripVerts]
    · intro u hu v hv
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons, Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hsh Eab Eda a (hne' _ _ (by simp [Eab, Eda, Sym2.eq_iff]; tauto)) (by simp [Eab]) (by simp [Eda])
      · exact hsh Eab Ebc b (hne' _ _ (by simp [Eab, Ebc, Sym2.eq_iff]; tauto)) (by simp [Eab]) (by simp [Ebc])
      · exact hsh Ecd Eda d (hne' _ _ (by simp [Ecd, Eda, Sym2.eq_iff]; tauto)) (by simp [Ecd]) (by simp [Eda])
      · exact hsh Ecd Ebc c (hne' _ _ (by simp [Ecd, Ebc, Sym2.eq_iff]; tauto)) (by simp [Ecd]) (by simp [Ebc])
    · intro u hu v hv
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons, Set.union_empty, Set.mem_union, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hsh Eda Eab a (hne' _ _ (by simp [Eab, Eda, Sym2.eq_iff]; tauto)) (by simp [Eda]) (by simp [Eab])
      · exact hsh Eda Ecd d (hne' _ _ (by simp [Ecd, Eda, Sym2.eq_iff]; tauto)) (by simp [Eda]) (by simp [Ecd])
      · exact hsh Ebc Eab b (hne' _ _ (by simp [Eab, Ebc, Sym2.eq_iff]; tauto)) (by simp [Ebc]) (by simp [Eab])
      · exact hsh Ebc Ecd c (hne' _ _ (by simp [Ecd, Ebc, Sym2.eq_iff]; tauto)) (by simp [Ebc]) (by simp [Ecd])
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Or.inl hP11
    · exact Or.inl hP12
    · exact Or.inl hP21
    · exact Or.inr hP22
  · intro i i' hii'
    fin_cases i <;> fin_cases i' <;> simp at hii'
    exact ⟨0, 1, by simp, Or.inl ⟨Or.inl ⟨hP11, hP21⟩, Or.inl ⟨hP12, hP22⟩⟩⟩
  · intro j j' hjj'
    fin_cases j <;> fin_cases j' <;> simp at hjj'
    exact ⟨0, 1, by simp, Or.inl ⟨Or.inl ⟨hP11, hP21⟩, Or.inl ⟨hP12, hP22⟩⟩⟩
theorem S9d_track {W' U : Type*} (J : SimpleGraph W') (H : SimpleGraph U) (φ : W' → U)
    (P : W' → W' → List U) (hS : IsSubdivisionVia J H φ P) (u v : W') (huv : J.Adj u v) :
    (∀ t t', t < (P u v).length → t' < (P u v).length →
        (P u v).getD t (φ u) = (P u v).getD t' (φ u) → t = t') ∧
    (∀ t, t + 1 < (P u v).length → H.Adj ((P u v).getD t (φ u)) ((P u v).getD (t + 1) (φ u))) ∧
    2 ≤ (P u v).length ∧ (P u v).getD 0 (φ u) = φ u ∧
    (P u v).getD ((P u v).length - 1) (φ u) = φ v ∧
    (∀ z, z ∈ P u v ↔ ∃ t, t < (P u v).length ∧ (P u v).getD t (φ u) = z) := by
  have hp := hS.2.1 u v huv
  have hl : 2 ≤ (P u v).length :=
    S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hS.1 h))
  refine ⟨?_, ?_, hl, ?_, ?_, ?_⟩
  · intro t t' ht ht' h
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht'] at h
    exact (hp.1.2.1.getElem_inj_iff).mp h
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
    exact List.isChain_iff_getElem.mp hp.1.2.2 t ht
  · have := hp.2.1
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · have := hp.2.2.1
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj this
  · intro z
    constructor
    · intro hz
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hz
      exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩
    · rintro ⟨t, ht, rfl⟩
      rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem ht
theorem S9d_fin2 (x y z : Fin 2) (h : x ≠ y) : x = z ↔ y ≠ z := by
  revert x y z; decide
theorem S9d_parity {U : Type*} (H : SimpleGraph U) (col : H.Coloring (Fin 2)) (pf : ℕ → U) (L : ℕ)
    (hadj : ∀ t, t + 1 < L → H.Adj (pf t) (pf (t + 1))) :
    ∀ t, t < L → (col (pf t) = col (pf 0) ↔ Even t) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 : col (pf t) ≠ col (pf (t + 1)) := col.valid (hadj t ht)
    rw [Nat.even_add_one, ← h1]
    exact (S9d_fin2 _ _ _ (Ne.symm h2)).trans (by tauto)
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hA : Appears (⊤ : SimpleGraph (Fin 4)) G)
    (hdeg : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G) :
    ∃ L : Striation V, IsStriation G L := by
  obtain ⟨n, H, ⟨φ, P, hS⟩, hbip, ⟨e⟩⟩ := hA
  have hdg : IsDegenerateK4Subdivision H := by
    by_contra hnd
    refine hdeg ⟨n, H, ⟨φ, P, hS⟩, hbip, ?_, ⟨e⟩⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hnd h
    · exact h ⟨SimpleGraph.Iso.refl⟩
  obtain ⟨a, b, c, d, hnd, hba, hbb, hbc, hbd, hab, hbc', hcd, hda⟩ := hdg
  obtain ⟨i1, rfl⟩ := S9d_branch_range _ H φ P hS a hba
  obtain ⟨i2, rfl⟩ := S9d_branch_range _ H φ P hS b hbb
  obtain ⟨i3, rfl⟩ := S9d_branch_range _ H φ P hS c hbc
  obtain ⟨i4, rfl⟩ := S9d_branch_range _ H φ P hS d hbd
  have hinj := hS.1
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩ := hnd
  have n13 : i1 ≠ i3 := fun h => h13 (by rw [h])
  have n24 : i2 ≠ i4 := fun h => h24 (by rw [h])
  have a13 : (⊤ : SimpleGraph (Fin 4)).Adj i1 i3 := n13
  have a24 : (⊤ : SimpleGraph (Fin 4)).Adj i2 i4 := n24
  obtain ⟨hinjp, hadjp, hLp, hp0, hpL, hmemp⟩ := S9d_track _ H φ P hS i1 i3 a13
  obtain ⟨hinjq, hadjq, hLq, hq0, hqL, hmemq⟩ := S9d_track _ H φ P hS i2 i4 a24
  set pf : ℕ → Fin n := fun t => (P i1 i3).getD t (φ i1) with hpf
  set qf : ℕ → Fin n := fun t => (P i2 i4).getD t (φ i2) with hqf
  have hoff : ∀ u v (huv : (⊤ : SimpleGraph (Fin 4)).Adj u v) k, φ k ≠ φ u → φ k ≠ φ v →
      φ k ∉ P u v := by
    intro u v huv k hku hkv hk
    have hp := hS.2.1 u v huv
    have hl : 2 ≤ (P u v).length := S9b_len2 _ _ _ hp.2.1 hp.2.2.1 (fun h => huv.ne (hinj h))
    exact hp.2.2.2.2 _ ((S9b_interior_iff _ hp.1.2.1 hl _ _ hp.2.1 hp.2.2.1 _).mpr ⟨hk, hku, hkv⟩)
      ⟨k, rfl⟩
  have hpb : ∀ t, t < (P i1 i3).length → pf t ≠ φ i2 := fun t ht h =>
    hoff i1 i3 a13 i2 (Ne.symm h12) h23 ((hmemp _).mpr ⟨t, ht, h⟩)
  have hpd : ∀ t, t < (P i1 i3).length → pf t ≠ φ i4 := fun t ht h =>
    hoff i1 i3 a13 i4 (Ne.symm h14) (Ne.symm h34) ((hmemp _).mpr ⟨t, ht, h⟩)
  have hqa : ∀ t, t < (P i2 i4).length → qf t ≠ φ i1 := fun t ht h =>
    hoff i2 i4 a24 i1 h12 h14 ((hmemq _).mpr ⟨t, ht, h⟩)
  have hqc : ∀ t, t < (P i2 i4).length → qf t ≠ φ i3 := fun t ht h =>
    hoff i2 i4 a24 i3 (Ne.symm h23) h34 ((hmemq _).mpr ⟨t, ht, h⟩)
  have hpq : ∀ t t', t < (P i1 i3).length → t' < (P i2 i4).length → pf t ≠ qf t' := by
    intro t t' ht ht' h
    have hz1 : pf t ∈ P i1 i3 := (hmemp _).mpr ⟨t, ht, rfl⟩
    have hz2 : pf t ∈ P i2 i4 := (hmemq _).mpr ⟨t', ht', h.symm⟩
    by_cases hr : pf t ∈ Set.range φ
    · obtain ⟨k, hk⟩ := hr
      rw [← hk] at hz1 hz2
      by_cases k1 : φ k = φ i1
      · exact hqa t' ht' (h ▸ hk.symm.trans k1 ▸ rfl)
      by_cases k3 : φ k = φ i3
      · exact hqc t' ht' (h ▸ hk.symm.trans k3 ▸ rfl)
      exact hoff i1 i3 a13 k k1 k3 hz1
    · have hp := hS.2.1 i1 i3 a13
      have hint : pf t ∈ (P i1 i3).tail.dropLast :=
        (S9b_interior_iff _ hp.1.2.1 hLp _ _ hp.2.1 hp.2.2.1 _).mpr
          ⟨hz1, fun h' => hr ⟨i1, h'.symm⟩, fun h' => hr ⟨i3, h'.symm⟩⟩
      refine hS.2.2.1 i1 i3 i2 i4 a13 a24 ?_ _ hint hz2
      intro hs
      rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h12 (by rw [h1])
      · exact h14 (by rw [h1])
  obtain ⟨col⟩ := hbip
  have hcp := S9d_parity H col pf _ hadjp
  have hcq := S9d_parity H col qf _ hadjq
  have hca : col (φ i1) = col (φ i3) :=
    (S9d_fin2 _ _ _ (col.valid hab)).mpr (col.valid hbc')
  have hcb : col (φ i2) = col (φ i4) :=
    (S9d_fin2 _ _ _ (col.valid hbc')).mpr (col.valid hcd)
  have hep : Even ((P i1 i3).length - 1) := by
    have := (hcp ((P i1 i3).length - 1) (by omega)).mp
    apply this; simp only [hpf]; rw [hpL, hp0]; exact hca.symm
  have heq : Even ((P i2 i4).length - 1) := by
    have := (hcq ((P i2 i4).length - 1) (by omega)).mp
    apply this; simp only [hqf]; rw [hqL, hq0]; exact hcb.symm
  have hoddp : Odd (P i1 i3).length := by
    obtain ⟨k, hk⟩ := hep; exact ⟨k, by omega⟩
  have hoddq : Odd (P i2 i4).length := by
    obtain ⟨k, hk⟩ := heq; exact ⟨k, by omega⟩
  have hLp3 : 3 ≤ (P i1 i3).length := by
    obtain ⟨k, hk⟩ := hoddp
    by_contra h
    have hk1 : k = 0 := by omega
    omega
  have hLq3 : 3 ≤ (P i2 i4).length := by
    obtain ⟨k, hk⟩ := hoddq
    by_contra h
    have hk1 : k = 0 := by omega
    omega
  exact S9d_assemble G H e pf _ hinjp hadjp hLp hLp3 hoddp qf _ hinjq hadjq hLq hLq3 hoddq
    (φ i1) (φ i2) (φ i3) (φ i4) hab hbc' hcd hda h13 h24 hp0 hpL hq0 hqL hpb hpd hqa hqc hpq
