-- Prove2me | solution 1 for DynApproxIdx.Main.static_errata_corrected_paths
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T10:47:44.724566+00:00
-- url     : https://prove2.me/submissions/71effb5d-9e86-4fd4-ae30-f1e2def3912c

import Definitions.hex_9c.hex_34.Def_DynApproxIdx_Main_StaticDescriptorCorrections
import Theorems.hex_ea.hex_34.Thm_DynApproxIdx_Main_static_errata_descriptor_lce
import Theorems.hex_a0.hex_f0.Thm_DynApproxIdx_Main_static_errata_descriptor_edits
set_option autoImplicit false
namespace DynApproxIdx.Main.ErrataCosts

theorem Seg.word_cut_corr (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.cut d).word src = (s.word src).take d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.cut, List.length_take, List.length_drop] at h ⊢
    rw [List.take_take]
    congr 1
    omega
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.cut, Seg.word]

theorem Seg.word_rest_corr (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (h : d < s.len src) :
    (s.rest d).word src = (s.word src).drop d := by
  cases s with
  | span g o l =>
    simp only [Seg.len, Seg.word, Seg.rest, List.length_take, List.length_drop] at h ⊢
    rw [List.drop_take, List.drop_drop]
    all_goals (first | rfl | (congr 2; omega) | simp [Nat.add_comm])
  | lit a =>
    simp only [Seg.len, Seg.word, List.length_singleton] at h
    have : d = 0 := by omega
    subst this
    simp [Seg.rest, Seg.word]

theorem Desc.word_take_corr (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.take src d).word src = (D.word src).take d := by
  induction D with
  | nil => intro d; simp [Desc.take, Desc.word]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.take, Desc.word]
    · by_cases hl : d < s.len src
      · have h1 : (Desc.take src d (s :: D)) = [s.cut d] := by simp [Desc.take, h0, hl]
        rw [h1]
        simp only [Desc.word, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [Seg.word_cut_corr src s d hl]
        have : d ≤ (s.word src).length := le_of_lt hl
        rw [List.take_append_of_le_length this]
      · have h1 : (Desc.take src d (s :: D)) = s :: Desc.take src (d - s.len src) D := by
          simp [Desc.take, h0, hl]
        rw [h1]
        have h2 := ih (d - s.len src)
        simp only [Desc.word, List.flatMap_cons] at h2 ⊢
        have hle : (s.word src).length ≤ d := by
          have := hl; simp only [Seg.len] at this; omega
        rw [h2, List.take_append, List.take_of_length_le hle]
        all_goals (first | rfl | simp [Seg.len])

theorem Desc.word_drop_corr (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (D.drop src d).word src = (D.word src).drop d := by
  induction D with
  | nil => intro d; simp [Desc.drop, Desc.word]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.drop]
    · by_cases hl : d < s.len src
      · have h1 : (Desc.drop src d (s :: D)) = s.rest d :: D := by simp [Desc.drop, h0, hl]
        rw [h1]
        simp only [Desc.word, List.flatMap_cons]
        rw [Seg.word_rest_corr src s d hl, List.drop_append_of_le_length (le_of_lt hl)]
      · have h1 : (Desc.drop src d (s :: D)) = Desc.drop src (d - s.len src) D := by
          simp [Desc.drop, h0, hl]
        rw [h1, ih]
        simp only [Desc.word, List.flatMap_cons]
        have hle : (s.word src).length ≤ d := by
          have := hl; simp only [Seg.len] at this; omega
        rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
        rfl

theorem Desc.word_insertAt_corr (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.insertAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop d :=
  (DynApproxIdx.Main.static_errata_descriptor_edits src D d b).1

theorem Desc.word_deleteAt_corr (src : ℕ → List ℕ) (D : Desc) (d : ℕ) :
    (D.deleteAt src d).word src = (D.word src).take d ++ (D.word src).drop (d+1) :=
  (DynApproxIdx.Main.static_errata_descriptor_edits src D d 0).2.1

theorem Desc.word_substAt_corr (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.substAt src d b).word src = (D.word src).take d ++ b :: (D.word src).drop (d+1) :=
  (DynApproxIdx.Main.static_errata_descriptor_edits src D d b).2.2.1

theorem Desc.size_insertAt_corr (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.insertAt src d b).length ≤ D.length + 2 :=
  (DynApproxIdx.Main.static_errata_descriptor_edits src D d b).2.2.2.1

theorem Desc.size_deleteAt_corr (src : ℕ → List ℕ) (D : Desc) (d : ℕ) :
    (D.deleteAt src d).length ≤ D.length + 1 :=
  (DynApproxIdx.Main.static_errata_descriptor_edits src D d 0).2.2.2.2.1

theorem Desc.size_substAt_corr (src : ℕ → List ℕ) (D : Desc) (d b : ℕ) :
    (D.substAt src d b).length ≤ D.length + 2 :=
  (DynApproxIdx.Main.static_errata_descriptor_edits src D d b).2.2.2.2.2

end DynApproxIdx.Main.ErrataCosts
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

theorem desc_valid_nil (src : ℕ → List ℕ) : Desc.Valid src [] := by
  unfold Desc.Valid
  intro s hs
  simp at hs

theorem desc_valid_cons (src : ℕ → List ℕ) (s : Seg) (D : Desc) :
    Desc.Valid src (s :: D) ↔ s.Valid src ∧ Desc.Valid src D := by
  unfold Desc.Valid
  constructor
  · intro h
    exact ⟨h s (List.mem_cons.mpr (Or.inl rfl)), fun x hx => h x (List.mem_cons.mpr (Or.inr hx))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact h2 x hx

theorem desc_valid_append (src : ℕ → List ℕ) (D E : Desc) :
    Desc.Valid src (D ++ E) ↔ Desc.Valid src D ∧ Desc.Valid src E := by
  unfold Desc.Valid
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append.mpr (Or.inl hx)),
      fun x hx => h x (List.mem_append.mpr (Or.inr hx))⟩
  · rintro ⟨h1, h2⟩ x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

theorem desc_valid_lit (src : ℕ → List ℕ) (a : ℕ) : Desc.Valid src [Seg.lit a] := by
  have h : Desc.Valid src (Seg.lit a :: []) :=
    (desc_valid_cons src _ _).mpr ⟨by simp [Seg.Valid], desc_valid_nil src⟩
  exact h

theorem seg_len_of_valid (src : ℕ → List ℕ) (s : Seg) (hs : s.Valid src) : s.len src = s.n := by
  cases s with
  | span h o l =>
    have hs' : o + l ≤ (src h).length := hs
    simp only [Seg.len, Seg.word, Seg.n, List.length_take, List.length_drop]
    omega
  | lit a => simp [Seg.len, Seg.word, Seg.n]

theorem seg_word_length (src : ℕ → List ℕ) (s : Seg) (hs : s.Valid src) :
    (s.word src).length = s.n := seg_len_of_valid src s hs

theorem seg_valid_cut (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (hs : s.Valid src) (hd : d ≤ s.n) :
    (Seg.cut d s).Valid src := by
  cases s with
  | span h o l =>
    have hs' : o + l ≤ (src h).length := hs
    have hd' : d ≤ l := hd
    simp only [Seg.cut, Seg.Valid]
    omega
  | lit a =>
    by_cases h0 : d = 0
    · subst h0
      simp [Seg.cut, Seg.Valid]
    · simp [Seg.cut, h0, Seg.Valid]

theorem seg_valid_rest (src : ℕ → List ℕ) (s : Seg) (d : ℕ) (hs : s.Valid src) (hd : d ≤ s.n) :
    (Seg.rest d s).Valid src := by
  cases s with
  | span h o l =>
    have hs' : o + l ≤ (src h).length := hs
    have hd' : d ≤ l := hd
    simp only [Seg.rest, Seg.Valid]
    omega
  | lit a => simp [Seg.rest, Seg.Valid]

theorem seg_n_cut (s : Seg) (d : ℕ) (hd0 : 0 < d) (hd : d < s.n) : (Seg.cut d s).n = d := by
  cases s with
  | span h o l => simp [Seg.cut, Seg.n]
  | lit a =>
    simp only [Seg.n] at hd
    omega

theorem seg_n_rest (s : Seg) (d : ℕ) (hd : d < s.n) : (Seg.rest d s).n = s.n - d := by
  cases s with
  | span h o l => simp [Seg.rest, Seg.n]
  | lit a =>
    have h0 : d = 0 := by
      simp only [Seg.n] at hd
      omega
    subst h0
    simp [Seg.rest, Seg.n]

theorem desc_total_nil : Desc.total [] = 0 := by simp [Desc.total]

theorem desc_total_cons (s : Seg) (D : Desc) : Desc.total (s :: D) = s.n + Desc.total D := by
  simp [Desc.total]

theorem desc_total_append (D E : Desc) : Desc.total (D ++ E) = Desc.total D + Desc.total E := by
  simp [Desc.total, List.map_append, List.sum_append]

theorem desc_total_lit (a : ℕ) : Desc.total [Seg.lit a] = 1 := by
  simp [Desc.total, Seg.n]

theorem desc_word_nil (src : ℕ → List ℕ) : Desc.word src [] = [] := by simp [Desc.word]

theorem desc_word_cons (src : ℕ → List ℕ) (s : Seg) (D : Desc) :
    Desc.word src (s :: D) = s.word src ++ Desc.word src D := by
  simp [Desc.word, List.flatMap_cons]

theorem desc_word_append (src : ℕ → List ℕ) (D E : Desc) :
    Desc.word src (D ++ E) = Desc.word src D ++ Desc.word src E := by
  simp [Desc.word, List.flatMap_append]

theorem desc_word_lit (src : ℕ → List ℕ) (a : ℕ) : Desc.word src [Seg.lit a] = [a] := by
  simp [Desc.word, Seg.word]

theorem desc_total_eq_len (src : ℕ → List ℕ) (D : Desc) :
    Desc.Valid src D → Desc.total D = (Desc.word src D).length := by
  induction D with
  | nil =>
    intro _
    simp [Desc.total, Desc.word]
  | cons s D ih =>
    intro hD
    obtain ⟨hs, hD'⟩ := (desc_valid_cons src s D).mp hD
    rw [desc_total_cons, desc_word_cons, List.length_append, ih hD', seg_word_length src s hs]

theorem desc_valid_take (src : ℕ → List ℕ) (D : Desc) :
    Desc.Valid src D → ∀ d, Desc.Valid src (Desc.take src d D) := by
  induction D with
  | nil =>
    intro _ d
    simpa [Desc.take] using desc_valid_nil src
  | cons s D ih =>
    intro hD d
    obtain ⟨hs, hD'⟩ := (desc_valid_cons src s D).mp hD
    by_cases h0 : d = 0
    · subst h0
      simpa [Desc.take] using desc_valid_nil src
    · by_cases hl : d < s.len src
      · have h1 : Desc.take src d (s :: D) = [Seg.cut d s] := by simp [Desc.take, h0, hl]
        rw [h1]
        have hn : d ≤ s.n := by
          have := seg_len_of_valid src s hs
          omega
        exact (desc_valid_cons src _ _).mpr ⟨seg_valid_cut src s d hs hn, desc_valid_nil src⟩
      · have h1 : Desc.take src d (s :: D) = s :: Desc.take src (d - s.len src) D := by
          simp [Desc.take, h0, hl]
        rw [h1]
        exact (desc_valid_cons src _ _).mpr ⟨hs, ih hD' _⟩

theorem desc_valid_drop (src : ℕ → List ℕ) (D : Desc) :
    Desc.Valid src D → ∀ d, Desc.Valid src (Desc.drop src d D) := by
  induction D with
  | nil =>
    intro _ d
    simpa [Desc.drop] using desc_valid_nil src
  | cons s D ih =>
    intro hD d
    obtain ⟨hs, hD'⟩ := (desc_valid_cons src s D).mp hD
    by_cases h0 : d = 0
    · subst h0
      simpa [Desc.drop] using hD
    · by_cases hl : d < s.len src
      · have h1 : Desc.drop src d (s :: D) = Seg.rest d s :: D := by simp [Desc.drop, h0, hl]
        rw [h1]
        have hn : d ≤ s.n := by
          have := seg_len_of_valid src s hs
          omega
        exact (desc_valid_cons src _ _).mpr ⟨seg_valid_rest src s d hs hn, hD'⟩
      · have h1 : Desc.drop src d (s :: D) = Desc.drop src (d - s.len src) D := by
          simp [Desc.drop, h0, hl]
        rw [h1]
        exact ih hD' _

theorem desc_total_take (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d : ℕ) :
    Desc.total (Desc.take src d D) = min d (Desc.total D) := by
  rw [desc_total_eq_len src _ (desc_valid_take src D hD d), Desc.word_take_corr,
    List.length_take, ← desc_total_eq_len src D hD]

theorem desc_total_drop (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d : ℕ) :
    Desc.total (Desc.drop src d D) = Desc.total D - d := by
  rw [desc_total_eq_len src _ (desc_valid_drop src D hD d), Desc.word_drop_corr,
    List.length_drop, ← desc_total_eq_len src D hD]

theorem desc_size_take_le (src : ℕ → List ℕ) (D : Desc) :
    ∀ d, (Desc.take src d D).length ≤ D.length := by
  induction D with
  | nil => intro d; simp [Desc.take]
  | cons s D ih =>
    intro d
    by_cases h0 : d = 0
    · subst h0; simp [Desc.take]
    · by_cases hl : d < s.len src
      · simp [Desc.take, h0, hl]
      · simp only [Desc.take, h0, hl, if_false, List.length_cons]
        have := ih (d - s.len src)
        omega

theorem desc_valid_insertAt (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d b : ℕ) :
    Desc.Valid src (D.insertAt src d b) := by
  unfold Desc.insertAt
  exact (desc_valid_append src _ _).mpr
    ⟨(desc_valid_append src _ _).mpr ⟨desc_valid_take src D hD d, desc_valid_lit src b⟩,
      desc_valid_drop src D hD d⟩

theorem desc_valid_deleteAt (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d : ℕ) :
    Desc.Valid src (D.deleteAt src d) := by
  unfold Desc.deleteAt
  exact (desc_valid_append src _ _).mpr ⟨desc_valid_take src D hD d, desc_valid_drop src D hD (d+1)⟩

theorem desc_valid_substAt (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d b : ℕ) :
    Desc.Valid src (D.substAt src d b) := by
  unfold Desc.substAt
  exact (desc_valid_append src _ _).mpr
    ⟨(desc_valid_append src _ _).mpr ⟨desc_valid_take src D hD d, desc_valid_lit src b⟩,
      desc_valid_drop src D hD (d+1)⟩

theorem desc_total_insertAt (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d b : ℕ) :
    Desc.total (D.insertAt src d b) = Desc.total D + 1 := by
  unfold Desc.insertAt
  rw [desc_total_append, desc_total_append, desc_total_take src D hD, desc_total_lit,
    desc_total_drop src D hD]
  omega

theorem desc_total_deleteAt (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d : ℕ)
    (h : d < Desc.total D) : Desc.total (D.deleteAt src d) = Desc.total D - 1 := by
  unfold Desc.deleteAt
  rw [desc_total_append, desc_total_take src D hD, desc_total_drop src D hD]
  omega

theorem desc_total_substAt (src : ℕ → List ℕ) (D : Desc) (hD : Desc.Valid src D) (d b : ℕ)
    (h : d < Desc.total D) : Desc.total (D.substAt src d b) = Desc.total D := by
  unfold Desc.substAt
  rw [desc_total_append, desc_total_append, desc_total_take src D hD, desc_total_lit,
    desc_total_drop src D hD]
  omega

theorem corpusDesc_valid (src : ℕ → List ℕ) (h : ℕ) : Desc.Valid src (corpusDesc src h) := by
  unfold corpusDesc
  exact (desc_valid_cons src _ _).mpr ⟨by simp [Seg.Valid, plen], desc_valid_nil src⟩

theorem corpusDesc_word (src : ℕ → List ℕ) (h : ℕ) : Desc.word src (corpusDesc src h) = src h := by
  simp [corpusDesc, Desc.word, Seg.word, plen]

theorem corpusDesc_length (src : ℕ → List ℕ) (h : ℕ) : (corpusDesc src h).length = 1 := by
  simp [corpusDesc]

theorem corpusDesc_total (src : ℕ → List ℕ) (h : ℕ) : Desc.total (corpusDesc src h) = (src h).length := by
  simp [corpusDesc, Desc.total, Seg.n, plen]

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

theorem d4_lce (src : ℕ → List ℕ) (R W : Desc) (hR : Desc.Valid src R) (hW : Desc.Valid src W) :
    lceD src R W = lcp (Desc.word src R) (Desc.word src W) :=
  static_errata_descriptor_lce.1 src R W hR hW

theorem d4_descAt (src : ℕ → List ℕ) (R : Desc) (hR : Desc.Valid src R) (i : ℕ) :
    (descAt src R i).1 = (Desc.word src R)[i]? :=
  static_errata_descriptor_lce.2.2.1 src R i hR

theorem d4_walk_len (src : ℕ → List ℕ) (D E : Desc) : (walkC src D E).cost.len = 0 :=
  (static_errata_descriptor_lce.2.1 src D E).2.2.1

theorem d4_walk_probes (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.lce + (walkC src D E).cost.letter ≤ (walkC src D E).cost.iter :=
  (static_errata_descriptor_lce.2.1 src D E).2.2.2

theorem d4_walk_iter (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.iter ≤ D.length + E.length :=
  (static_errata_descriptor_lce.2.1 src D E).1

theorem d4_walk_outer (src : ℕ → List ℕ) (D E : Desc) :
    (walkC src D E).cost.outer ≤ D.length :=
  (static_errata_descriptor_lce.2.1 src D E).2.1

theorem d4_descAt_cost (src : ℕ → List ℕ) (D : Desc) (i : ℕ) :
    (descAt src D i).2.letter ≤ 1 ∧ (descAt src D i).2.lce = 0 ∧ (descAt src D i).2.len = 0 ∧
      (descAt src D i).2.outer = 0 ∧ (descAt src D i).2.iter ≤ D.length :=
  static_errata_descriptor_lce.2.2.2.1 src D i

theorem d4_lcp_le_left : ∀ (u v : Word), lcp u v ≤ u.length
  | [], v => by simp [lcp]
  | x :: u, [] => by simp [lcp]
  | x :: u, y :: v => by
    by_cases h : x = y
    · have e : lcp (x :: u) (y :: v) = 1 + lcp u v := by simp [lcp, h]
      have ih := d4_lcp_le_left u v
      rw [e, List.length_cons]
      omega
    · have e : lcp (x :: u) (y :: v) = 0 := by simp [lcp, h]
      rw [e]
      omega

theorem d4_lcp_le_right : ∀ (u v : Word), lcp u v ≤ v.length
  | [], v => by simp [lcp]
  | x :: u, [] => by simp [lcp]
  | x :: u, y :: v => by
    by_cases h : x = y
    · have e : lcp (x :: u) (y :: v) = 1 + lcp u v := by simp [lcp, h]
      have ih := d4_lcp_le_right u v
      rw [e, List.length_cons]
      omega
    · have e : lcp (x :: u) (y :: v) = 0 := by simp [lcp, h]
      rw [e]
      omega

theorem d4_drop_cons : ∀ (l : List ℕ) (d : ℕ), d < l.length →
    l.drop d = (l[d]?).getD 0 :: l.drop (d + 1)
  | [], d, h => by simp at h
  | x :: l, 0, _ => by simp
  | x :: l, d + 1, h => by
    have h' : d < l.length := by simpa using h
    simpa using d4_drop_cons l d h'

theorem copies_lt_lt (r s : Word) (hr : lcp r s < r.length) (hs : lcp r s < s.length) :
    copies r s = [s.take (lcp r s) ++ ((r[lcp r s]?).getD 0) :: s.drop (lcp r s),
                  s.take (lcp r s) ++ s.drop (lcp r s + 1),
                  s.take (lcp r s) ++ ((r[lcp r s]?).getD 0) :: s.drop (lcp r s + 1)] := by
  simp only [copies]
  rw [d4_drop_cons r _ hr, d4_drop_cons s _ hs]
  all_goals first | rfl | simp

theorem copies_lt_end (r s : Word) (hr : lcp r s < r.length) (hs : s.length ≤ lcp r s) :
    copies r s = [s.take (lcp r s) ++ [(r[lcp r s]?).getD 0]] := by
  simp only [copies]
  rw [d4_drop_cons r _ hr, List.drop_eq_nil_of_le hs]
  all_goals first | rfl | simp

theorem copies_ge (r s : Word) (hr : r.length ≤ lcp r s) : copies r s = [] := by
  simp only [copies]
  rw [List.drop_eq_nil_of_le hr]
  all_goals first | rfl | simp

theorem patterns_lt_lt (r p : Word) (hr : lcp r p < r.length) (hp : lcp r p < p.length) :
    patterns r p = [p.take (lcp r p) ++ p.drop (lcp r p + 1),
                    p.take (lcp r p) ++ ((r[lcp r p]?).getD 0) :: p.drop (lcp r p),
                    p.take (lcp r p) ++ ((r[lcp r p]?).getD 0) :: p.drop (lcp r p + 1)] := by
  simp only [patterns]
  rw [d4_drop_cons r _ hr, d4_drop_cons p _ hp]
  all_goals first | rfl | simp

theorem patterns_ge_left (r p : Word) (hr : r.length ≤ lcp r p) : patterns r p = [] := by
  simp only [patterns]
  rw [List.drop_eq_nil_of_le hr]
  all_goals first | rfl | simp

theorem patterns_end (r p : Word) (hp : p.length ≤ lcp r p) : patterns r p = [] := by
  simp only [patterns]
  rw [List.drop_eq_nil_of_le hp]
  generalize List.drop (lcp r p) r = x
  cases x <;> rfl

theorem hcorrected_lt_lt (r w : Word) (hr : lcp r w < r.length) (hw : lcp r w < w.length) :
    hcorrected r w = [w.take (lcp r w) ++ ((r[lcp r w]?).getD 0) :: w.drop (lcp r w + 1)] := by
  simp only [hcorrected]
  rw [d4_drop_cons r _ hr, d4_drop_cons w _ hw]
  all_goals first | rfl | simp

theorem hcorrected_ge_left (r w : Word) (hr : r.length ≤ lcp r w) : hcorrected r w = [] := by
  simp only [hcorrected]
  rw [List.drop_eq_nil_of_le hr]
  all_goals first | rfl | simp

theorem hcorrected_end (r w : Word) (hw : w.length ≤ lcp r w) : hcorrected r w = [] := by
  simp only [hcorrected]
  rw [List.drop_eq_nil_of_le hw]
  generalize List.drop (lcp r w) r = x
  cases x <;> rfl

theorem copiesD_pos (src : ℕ → List ℕ) (R W : Desc) (h1 : lceD src R W < Desc.total R)
    (h2 : lceD src R W < Desc.total W) :
    copiesD src R W =
      [Desc.insertAt src W (lceD src R W) (corrLetter src R (lceD src R W)),
       Desc.deleteAt src W (lceD src R W),
       Desc.substAt src W (lceD src R W) (corrLetter src R (lceD src R W))] := by
  simp only [copiesD]
  rw [if_pos h1, if_pos h2]

theorem copiesD_end (src : ℕ → List ℕ) (R W : Desc) (h1 : lceD src R W < Desc.total R)
    (h2 : ¬ lceD src R W < Desc.total W) :
    copiesD src R W =
      [Desc.take src (lceD src R W) W ++ [Seg.lit (corrLetter src R (lceD src R W))]] := by
  simp only [copiesD]
  rw [if_pos h1, if_neg h2]

theorem copiesD_ge (src : ℕ → List ℕ) (R W : Desc) (h1 : ¬ lceD src R W < Desc.total R) :
    copiesD src R W = [] := by
  simp only [copiesD]
  rw [if_neg h1]

theorem patternsD_pos (src : ℕ → List ℕ) (R P : Desc)
    (h : lceD src R P < Desc.total R ∧ lceD src R P < Desc.total P) :
    patternsD src R P =
      [Desc.deleteAt src P (lceD src R P),
       Desc.insertAt src P (lceD src R P) (corrLetter src R (lceD src R P)),
       Desc.substAt src P (lceD src R P) (corrLetter src R (lceD src R P))] := by
  simp only [patternsD]
  rw [if_pos h]

theorem patternsD_neg (src : ℕ → List ℕ) (R P : Desc)
    (h : ¬ (lceD src R P < Desc.total R ∧ lceD src R P < Desc.total P)) :
    patternsD src R P = [] := by
  simp only [patternsD]
  rw [if_neg h]

theorem correctedD_pos (src : ℕ → List ℕ) (R W : Desc)
    (h : lceD src R W < Desc.total R ∧ lceD src R W < Desc.total W) :
    correctedD src R W =
      [Desc.substAt src W (lceD src R W) (corrLetter src R (lceD src R W))] := by
  simp only [correctedD]
  rw [if_pos h]

theorem correctedD_neg (src : ℕ → List ℕ) (R W : Desc)
    (h : ¬ (lceD src R W < Desc.total R ∧ lceD src R W < Desc.total W)) :
    correctedD src R W = [] := by
  simp only [correctedD]
  rw [if_neg h]

theorem corr_facts (src : ℕ → List ℕ) (R W : Desc) (hR : Desc.Valid src R) (hW : Desc.Valid src W) :
    lceD src R W = lcp (Desc.word src R) (Desc.word src W) ∧
    Desc.total R = (Desc.word src R).length ∧ Desc.total W = (Desc.word src W).length ∧
    corrLetter src R (lcp (Desc.word src R) (Desc.word src W)) =
      ((Desc.word src R)[lcp (Desc.word src R) (Desc.word src W)]?).getD 0 := by
  refine ⟨d4_lce src R W hR hW, desc_total_eq_len src R hR, desc_total_eq_len src W hW, ?_⟩
  unfold corrLetter
  rw [d4_descAt src R hR]

theorem copiesD_words (src : ℕ → List ℕ) (R W : Desc) (hR : Desc.Valid src R)
    (hW : Desc.Valid src W) :
    (copiesD src R W).map (Desc.word src) = copies (Desc.word src R) (Desc.word src W) := by
  obtain ⟨hd, hr, hw, hb⟩ := corr_facts src R W hR hW
  by_cases h1 : lcp (Desc.word src R) (Desc.word src W) < (Desc.word src R).length
  · have h1' : lceD src R W < Desc.total R := by omega
    by_cases h2 : lcp (Desc.word src R) (Desc.word src W) < (Desc.word src W).length
    · have h2' : lceD src R W < Desc.total W := by omega
      rw [copiesD_pos src R W h1' h2']
      refine Eq.trans ?_ (copies_lt_lt _ _ h1 h2).symm
      simp only [List.map_cons, List.map_nil, Desc.word_insertAt_corr, Desc.word_deleteAt_corr,
        Desc.word_substAt_corr, hd, hb]
    · have h2' : ¬ lceD src R W < Desc.total W := by omega
      rw [copiesD_end src R W h1' h2']
      refine Eq.trans ?_ (copies_lt_end _ _ h1 (by omega)).symm
      simp only [List.map_cons, List.map_nil, desc_word_append, desc_word_lit, Desc.word_take_corr,
        hd, hb]
  · have h1' : ¬ lceD src R W < Desc.total R := by omega
    rw [copiesD_ge src R W h1']
    exact (copies_ge _ _ (by omega)).symm

theorem patternsD_words (src : ℕ → List ℕ) (R P : Desc) (hR : Desc.Valid src R)
    (hP : Desc.Valid src P) :
    (patternsD src R P).map (Desc.word src) = patterns (Desc.word src R) (Desc.word src P) := by
  obtain ⟨hd, hr, hw, hb⟩ := corr_facts src R P hR hP
  by_cases h : lcp (Desc.word src R) (Desc.word src P) < (Desc.word src R).length ∧
      lcp (Desc.word src R) (Desc.word src P) < (Desc.word src P).length
  · have h' : lceD src R P < Desc.total R ∧ lceD src R P < Desc.total P := by omega
    rw [patternsD_pos src R P h']
    refine Eq.trans ?_ (patterns_lt_lt _ _ h.1 h.2).symm
    simp only [List.map_cons, List.map_nil, Desc.word_insertAt_corr, Desc.word_deleteAt_corr,
      Desc.word_substAt_corr, hd, hb]
  · have h' : ¬ (lceD src R P < Desc.total R ∧ lceD src R P < Desc.total P) := by omega
    rw [patternsD_neg src R P h']
    simp only [List.map_nil]
    rcases Nat.lt_or_ge (lcp (Desc.word src R) (Desc.word src P)) (Desc.word src R).length with
      h1 | h1
    · have h2 : (Desc.word src P).length ≤ lcp (Desc.word src R) (Desc.word src P) := by
        by_contra h3
        exact h ⟨h1, by omega⟩
      exact (patterns_end _ _ h2).symm
    · exact (patterns_ge_left _ _ h1).symm

theorem correctedD_words (src : ℕ → List ℕ) (R W : Desc) (hR : Desc.Valid src R)
    (hW : Desc.Valid src W) :
    (correctedD src R W).map (Desc.word src) = hcorrected (Desc.word src R) (Desc.word src W) := by
  obtain ⟨hd, hr, hw, hb⟩ := corr_facts src R W hR hW
  by_cases h : lcp (Desc.word src R) (Desc.word src W) < (Desc.word src R).length ∧
      lcp (Desc.word src R) (Desc.word src W) < (Desc.word src W).length
  · have h' : lceD src R W < Desc.total R ∧ lceD src R W < Desc.total W := by omega
    rw [correctedD_pos src R W h']
    refine Eq.trans ?_ (hcorrected_lt_lt _ _ h.1 h.2).symm
    simp only [List.map_cons, List.map_nil, Desc.word_substAt_corr, hd, hb]
  · have h' : ¬ (lceD src R W < Desc.total R ∧ lceD src R W < Desc.total W) := by omega
    rw [correctedD_neg src R W h']
    simp only [List.map_nil]
    rcases Nat.lt_or_ge (lcp (Desc.word src R) (Desc.word src W)) (Desc.word src R).length with
      h1 | h1
    · have h2 : (Desc.word src W).length ≤ lcp (Desc.word src R) (Desc.word src W) := by
        by_contra h3
        exact h ⟨h1, by omega⟩
      exact (hcorrected_end _ _ h2).symm
    · exact (hcorrected_ge_left _ _ h1).symm

theorem copiesD_ok (src : ℕ → List ℕ) (R W : Desc) (hW : Desc.Valid src W) :
    (copiesD src R W).length ≤ 3 ∧
      ∀ X ∈ copiesD src R W, Desc.Valid src X ∧ X.length ≤ W.length + 2 := by
  by_cases h1 : lceD src R W < Desc.total R
  · by_cases h2 : lceD src R W < Desc.total W
    · rw [copiesD_pos src R W h1 h2]
      refine ⟨by simp, ?_⟩
      intro X hX
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨desc_valid_insertAt src W hW _ _, Desc.size_insertAt_corr src W _ _⟩
      · exact ⟨desc_valid_deleteAt src W hW _, by
          have := Desc.size_deleteAt_corr src W (lceD src R W)
          omega⟩
      · exact ⟨desc_valid_substAt src W hW _ _, Desc.size_substAt_corr src W _ _⟩
    · rw [copiesD_end src R W h1 h2]
      refine ⟨by simp, ?_⟩
      intro X hX
      rw [List.mem_singleton] at hX
      subst hX
      refine ⟨(desc_valid_append src _ _).mpr ⟨desc_valid_take src W hW _, desc_valid_lit src _⟩, ?_⟩
      have := desc_size_take_le src W (lceD src R W)
      simp only [List.length_append, List.length_singleton]
      omega
  · rw [copiesD_ge src R W h1]
    exact ⟨by simp, fun X hX => by simp at hX⟩

theorem patternsD_ok (src : ℕ → List ℕ) (R P : Desc) (hP : Desc.Valid src P) :
    (patternsD src R P).length ≤ 3 ∧
      ∀ X ∈ patternsD src R P, Desc.Valid src X ∧ X.length ≤ P.length + 2 := by
  by_cases h : lceD src R P < Desc.total R ∧ lceD src R P < Desc.total P
  · rw [patternsD_pos src R P h]
    refine ⟨by simp, ?_⟩
    intro X hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact ⟨desc_valid_deleteAt src P hP _, by
        have := Desc.size_deleteAt_corr src P (lceD src R P)
        omega⟩
    · exact ⟨desc_valid_insertAt src P hP _ _, Desc.size_insertAt_corr src P _ _⟩
    · exact ⟨desc_valid_substAt src P hP _ _, Desc.size_substAt_corr src P _ _⟩
  · rw [patternsD_neg src R P h]
    exact ⟨by simp, fun X hX => by simp at hX⟩

theorem correctedD_ok (src : ℕ → List ℕ) (R W : Desc) (hW : Desc.Valid src W) :
    (correctedD src R W).length ≤ 1 ∧
      ∀ X ∈ correctedD src R W, Desc.Valid src X ∧ X.length ≤ W.length + 2 := by
  by_cases h : lceD src R W < Desc.total R ∧ lceD src R W < Desc.total W
  · rw [correctedD_pos src R W h]
    refine ⟨by simp, ?_⟩
    intro X hX
    rw [List.mem_singleton] at hX
    subst hX
    exact ⟨desc_valid_substAt src W hW _ _, Desc.size_substAt_corr src W _ _⟩
  · rw [correctedD_neg src R W h]
    exact ⟨by simp, fun X hX => by simp at hX⟩

theorem dcD_ok (edit : Bool) (src : ℕ → List ℕ) (R W : Desc) (hW : Desc.Valid src W) :
    (dcD edit src R W).length ≤ 3 ∧
      ∀ X ∈ dcD edit src R W, Desc.Valid src X ∧ X.length ≤ W.length + 2 := by
  cases edit
  · have h := correctedD_ok src R W hW
    have h3 : (correctedD src R W).length ≤ 3 := by have := h.1; omega
    simpa [dcD] using And.intro h3 h.2
  · simpa [dcD] using copiesD_ok src R W hW

theorem pcD_ok (edit : Bool) (src : ℕ → List ℕ) (R P : Desc) (hP : Desc.Valid src P) :
    (pcD edit src R P).length ≤ 3 ∧
      ∀ X ∈ pcD edit src R P, Desc.Valid src X ∧ X.length ≤ P.length + 2 := by
  cases edit
  · have h := correctedD_ok src R P hP
    have h3 : (correctedD src R P).length ≤ 3 := by have := h.1; omega
    simpa [pcD] using And.intro h3 h.2
  · simpa [pcD] using patternsD_ok src R P hP

theorem corrCost_bounds (src : ℕ → List ℕ) (R W : Desc) :
    (corrCost src R W).len = 0 ∧
    (corrCost src R W).lce + (corrCost src R W).letter ≤ R.length + W.length + 1 ∧
    (corrCost src R W).iter + (corrCost src R W).outer ≤ 3 * R.length + W.length ∧
    (corrCost src R W).lce ≤ R.length + W.length := by
  have h1 := d4_walk_len src R W
  have h2 := d4_walk_probes src R W
  have h3 := d4_walk_iter src R W
  have h4 := d4_walk_outer src R W
  obtain ⟨c1, c2, c3, c4, c5⟩ := d4_descAt_cost src R (lceD src R W)
  simp only [corrCost, Cost.add]
  refine ⟨by omega, by omega, by omega, by omega⟩

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

theorem stepOK_dcD (edit : Bool) (src : ℕ → List ℕ) : StepOK src (dcD edit src) :=
  fun R W _ hW => dcD_ok edit src R W hW

theorem stepOK_pcD (edit : Bool) (src : ℕ → List ℕ) : StepOK src (pcD edit src) :=
  fun R W _ hW => pcD_ok edit src R W hW

theorem alternatives_le (edit : Bool) (src : ℕ → List ℕ) (R W : Desc) (hW : Desc.Valid src W) :
    (dcD edit src R W).length ≤ 3 := (dcD_ok edit src R W hW).1

theorem edited_size (src : ℕ → List ℕ) (stp : StepFn) (hs : StepOK src stp) {j : ℕ} {D : Desc}
    (hE : Edited src stp j D) : Desc.Valid src D ∧ D.length ≤ 2 * j + 1 := by
  induction hE with
  | base h =>
    exact ⟨corpusDesc_valid src h, by have := corpusDesc_length src h; omega⟩
  | step hW hR hX ih =>
    obtain ⟨hv, hl⟩ := ih
    obtain ⟨hv', hl'⟩ := (hs _ _ hR hv).2 _ hX
    exact ⟨hv', by omega⟩
  | mono hD ih =>
    obtain ⟨hv, hl⟩ := ih
    exact ⟨hv, by omega⟩

theorem levelStep_mem (stp : StepFn) (R : Desc) (L : List Desc) (X : Desc) :
    X ∈ levelStep stp R L ↔ ∃ W, W ∈ L ∧ X ∈ stp R W := by
  simp [levelStep, List.mem_flatMap]

theorem levelStep_length (stp : StepFn) (R : Desc) :
    ∀ L : List Desc, (∀ W ∈ L, (stp R W).length ≤ 3) →
      (levelStep stp R L).length ≤ 3 * L.length
  | [], _ => by simp [levelStep]
  | W :: L, h => by
    have h1 := h W (List.mem_cons.mpr (Or.inl rfl))
    have h2 := levelStep_length stp R L (fun V hV => h V (List.mem_cons.mpr (Or.inr hV)))
    have e : levelStep stp R (W :: L) = stp R W ++ levelStep stp R L := by
      simp [levelStep, List.flatMap_cons]
    rw [e, List.length_append, List.length_cons]
    omega

theorem level_probe_work (src : ℕ → List ℕ) (R : Desc) (m : ℕ) :
    ∀ L : List Desc, (∀ W ∈ L, W.length ≤ m) →
      (L.map (fun W => (corrCost src R W).lce + (corrCost src R W).letter)).sum ≤
        L.length * (R.length + m + 1)
  | [], _ => by simp
  | W :: L, h => by
    have h1 := (corrCost_bounds src R W).2.1
    have hW := h W (List.mem_cons.mpr (Or.inl rfl))
    have ih := level_probe_work src R m L (fun V hV => h V (List.mem_cons.mpr (Or.inr hV)))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have e : (L.length + 1) * (R.length + m + 1) =
        L.length * (R.length + m + 1) + (R.length + m + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem editsBy_cons (w : Kind → ℕ) (k : Kind) (R : Desc) (ps : Path) :
    editsBy w ((k, R) :: ps) = w k + editsBy w ps := by
  simp [editsBy]

theorem edits_le (ps : Path) : rowEdits ps + patEdits ps ≤ ps.length := by
  induction ps with
  | nil => simp [rowEdits, patEdits, editsBy]
  | cons p ps ih =>
    obtain ⟨k, R⟩ := p
    have hk : k.rowEdit + k.patEdit ≤ 1 := by cases k <;> simp [Kind.rowEdit, Kind.patEdit]
    unfold rowEdits patEdits at ih ⊢
    rw [editsBy_cons, editsBy_cons, List.length_cons]
    omega

theorem alongBy_spec (src : ℕ → List ℕ) (stp : StepFn) (hs : StepOK src stp)
    (w : Kind → ℕ) (hw : ∀ k, w k ≤ 1) :
    ∀ (ps : Path) (n : ℕ) (L : List Desc), (∀ p ∈ ps, Desc.Valid src p.2) →
      (∀ W ∈ L, Desc.Valid src W ∧ W.length ≤ n) →
      (alongBy w stp ps L).length ≤ 3 ^ editsBy w ps * L.length ∧
      ∀ X ∈ alongBy w stp ps L, Desc.Valid src X ∧ X.length ≤ n + 2 * editsBy w ps := by
  intro ps
  induction ps with
  | nil =>
    intro n L _ hL
    refine ⟨by simp [alongBy, editsBy], fun X hX => ?_⟩
    have h := hL X hX
    simpa [alongBy, editsBy] using h
  | cons p ps ih =>
    obtain ⟨k, R⟩ := p
    intro n L hps hL
    have hR : Desc.Valid src R := hps (k, R) (List.mem_cons.mpr (Or.inl rfl))
    have hps' : ∀ q ∈ ps, Desc.Valid src q.2 := fun q hq => hps q (List.mem_cons.mpr (Or.inr hq))
    by_cases hk : w k = 0
    · have e : alongBy w stp ((k, R) :: ps) L = alongBy w stp ps L := by
        simp [alongBy, hk]
      rw [e, editsBy_cons, hk, Nat.zero_add]
      exact ih n L hps' hL
    · have hk1 : w k = 1 := by
        have := hw k
        omega
      have e : alongBy w stp ((k, R) :: ps) L = alongBy w stp ps (levelStep stp R L) := by
        simp [alongBy, hk]
      have hlen : (levelStep stp R L).length ≤ 3 * L.length :=
        levelStep_length stp R L (fun W hW => (hs R W hR (hL W hW).1).1)
      have hL' : ∀ W ∈ levelStep stp R L, Desc.Valid src W ∧ W.length ≤ n + 2 := by
        intro X hX
        obtain ⟨W, hW, hXW⟩ := (levelStep_mem stp R L X).mp hX
        obtain ⟨hv', hl'⟩ := (hs R W hR (hL W hW).1).2 X hXW
        have hLW := (hL W hW).2
        exact ⟨hv', by omega⟩
      obtain ⟨h1, h2⟩ := ih (n + 2) (levelStep stp R L) hps' hL'
      rw [e, editsBy_cons, hk1]
      refine ⟨?_, ?_⟩
      · calc (alongBy w stp ps (levelStep stp R L)).length
            ≤ 3 ^ editsBy w ps * (levelStep stp R L).length := h1
          _ ≤ 3 ^ editsBy w ps * (3 * L.length) := Nat.mul_le_mul_left _ hlen
          _ = 3 ^ (1 + editsBy w ps) * L.length := by
            first
              | (rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_assoc]; done)
              | (rw [Nat.add_comm 1, Nat.pow_succ]; ring)
      · intro X hX
        obtain ⟨hv3, hl3⟩ := h2 X hX
        exact ⟨hv3, by omega⟩

theorem rowsAlong_spec (src : ℕ → List ℕ) (stpR : StepFn) (hs : StepOK src stpR)
    (ps : Path) (hps : ∀ p ∈ ps, Desc.Valid src p.2) (h : ℕ) :
    (rowsAlong stpR ps [corpusDesc src h]).length ≤ 3 ^ rowEdits ps ∧
    ∀ X ∈ rowsAlong stpR ps [corpusDesc src h],
      Desc.Valid src X ∧ X.length ≤ 2 * rowEdits ps + 1 := by
  have hw : ∀ k : Kind, Kind.rowEdit k ≤ 1 := by intro k; cases k <;> simp [Kind.rowEdit]
  have := alongBy_spec src stpR hs Kind.rowEdit hw ps 1 [corpusDesc src h] hps (by
    intro W hW
    have : W = corpusDesc src h := by simpa using hW
    subst this
    exact ⟨corpusDesc_valid src h, (corpusDesc_length src h).le⟩)
  unfold rowsAlong rowEdits
  refine ⟨by simpa using this.1, fun X hX => ?_⟩
  obtain ⟨hv3, hl3⟩ := this.2 X hX
  exact ⟨hv3, by omega⟩

theorem patsAlong_spec (src : ℕ → List ℕ) (stpP : StepFn) (hs : StepOK src stpP)
    (ps : Path) (hps : ∀ p ∈ ps, Desc.Valid src p.2) (h : ℕ) :
    (patsAlong stpP ps [corpusDesc src h]).length ≤ 3 ^ patEdits ps ∧
    ∀ X ∈ patsAlong stpP ps [corpusDesc src h],
      Desc.Valid src X ∧ X.length ≤ 2 * patEdits ps + 1 := by
  have hw : ∀ k : Kind, Kind.patEdit k ≤ 1 := by intro k; cases k <;> simp [Kind.patEdit]
  have := alongBy_spec src stpP hs Kind.patEdit hw ps 1 [corpusDesc src h] hps (by
    intro W hW
    have : W = corpusDesc src h := by simpa using hW
    subst this
    exact ⟨corpusDesc_valid src h, (corpusDesc_length src h).le⟩)
  unfold patsAlong patEdits
  refine ⟨by simpa using this.1, fun X hX => ?_⟩
  obtain ⟨hv3, hl3⟩ := this.2 X hX
  exact ⟨hv3, by omega⟩

theorem lce_cost_along (src : ℕ → List ℕ) (stpR stpP : StepFn)
    (hR : StepOK src stpR) (hP : StepOK src stpP)
    (ps : Path) (hps : ∀ p ∈ ps, Desc.Valid src p.2) (hq hr : ℕ)
    (P W : Desc) (hPm : P ∈ patsAlong stpP ps [corpusDesc src hq])
    (hWm : W ∈ rowsAlong stpR ps [corpusDesc src hr]) :
    Desc.Valid src P ∧ Desc.Valid src W ∧
    P.length ≤ 2 * patEdits ps + 1 ∧ W.length ≤ 2 * rowEdits ps + 1 ∧
    (walkC src P W).cost.len = 0 ∧
    (walkC src P W).cost.lce + (walkC src P W).cost.letter ≤ 2 * ps.length + 2 ∧
    (walkC src P W).cost.iter ≤ 2 * ps.length + 2 ∧
    (walkC src P W).cost.outer ≤ 2 * patEdits ps + 1 := by
  obtain ⟨hPv, hPl⟩ := (patsAlong_spec src stpP hP ps hps hq).2 P hPm
  obtain ⟨hWv, hWl⟩ := (rowsAlong_spec src stpR hR ps hps hr).2 W hWm
  have he := edits_le ps
  have c1 := d4_walk_len src P W
  have c2 := d4_walk_probes src P W
  have c3 := d4_walk_iter src P W
  have c4 := d4_walk_outer src P W
  refine ⟨hPv, hWv, hPl, hWl, c1, ?_, ?_, ?_⟩ <;> omega

theorem lce_cost_rows_along (src : ℕ → List ℕ) (stpR : StepFn) (hR : StepOK src stpR)
    (ps : Path) (hps : ∀ p ∈ ps, Desc.Valid src p.2) (hr hr' : ℕ)
    (W1 W2 : Desc) (h1m : W1 ∈ rowsAlong stpR ps [corpusDesc src hr])
    (h2m : W2 ∈ rowsAlong stpR ps [corpusDesc src hr']) :
    (walkC src W1 W2).cost.len = 0 ∧
    (walkC src W1 W2).cost.lce + (walkC src W1 W2).cost.letter ≤ 4 * ps.length + 2 ∧
    (walkC src W1 W2).cost.iter ≤ 4 * ps.length + 2 ∧
    (walkC src W1 W2).cost.outer ≤ 2 * ps.length + 1 := by
  obtain ⟨_, h1l⟩ := (rowsAlong_spec src stpR hR ps hps hr).2 W1 h1m
  obtain ⟨_, h2l⟩ := (rowsAlong_spec src stpR hR ps hps hr').2 W2 h2m
  have he := edits_le ps
  have c1 := d4_walk_len src W1 W2
  have c2 := d4_walk_probes src W1 W2
  have c3 := d4_walk_iter src W1 W2
  have c4 := d4_walk_outer src W1 W2
  refine ⟨c1, ?_, ?_, ?_⟩ <;> omega

theorem alternatives_vs_edits (src : ℕ → List ℕ) (stpR : StepFn) (hR : StepOK src stpR)
    (ps : Path) (hps : ∀ p ∈ ps, Desc.Valid src p.2) (h : ℕ) :
    (rowsAlong stpR ps [corpusDesc src h]).length ≤ 3 ^ rowEdits ps ∧
    ∀ X ∈ rowsAlong stpR ps [corpusDesc src h], X.length ≤ 2 * rowEdits ps + 1 :=
  ⟨(rowsAlong_spec src stpR hR ps hps h).1, fun X hX => ((rowsAlong_spec src stpR hR ps hps h).2 X hX).2⟩

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

theorem hcorrected_eq (r w : Word) : hcorrected r w = HammingDispatch.corrected r w := by
  first
    | rfl
    | simp [hcorrected, HammingDispatch.corrected]

theorem dcD_words (edit : Bool) (src : ℕ → List ℕ) (R W : Desc) (hR : Desc.Valid src R)
    (hW : Desc.Valid src W) :
    (dcD edit src R W).map (Desc.word src) =
      StaticErrataOracleIndex.dc edit (Desc.word src R) (Desc.word src W) := by
  cases edit
  · have h := correctedD_words src R W hR hW
    rw [hcorrected_eq] at h
    simpa [dcD, StaticErrataOracleIndex.dc] using h
  · simpa [dcD, StaticErrataOracleIndex.dc] using copiesD_words src R W hR hW

theorem pcD_words (edit : Bool) (src : ℕ → List ℕ) (R P : Desc) (hR : Desc.Valid src R)
    (hP : Desc.Valid src P) :
    (pcD edit src R P).map (Desc.word src) =
      StaticErrataOracleIndex.pc edit (Desc.word src R) (Desc.word src P) := by
  cases edit
  · have h := correctedD_words src R P hR hP
    rw [hcorrected_eq] at h
    simpa [pcD, StaticErrataOracleIndex.pc] using h
  · simpa [pcD, StaticErrataOracleIndex.pc] using patternsD_words src R P hR hP

theorem expandD_words (edit : Bool) (src : ℕ → List ℕ) (R : Desc) (hR : Desc.Valid src R) :
    ∀ rows : List (ℕ × Desc), (∀ x ∈ rows, Desc.Valid src x.2) →
      rowWords src (expandD edit src R rows) =
        StaticErrataOracleIndex.expand edit (Desc.word src R) (rowWords src rows)
  | [], _ => by simp [rowWords, expandD, StaticErrataOracleIndex.expand]
  | x :: rows, hrows => by
    have hx : Desc.Valid src x.2 := hrows x (List.mem_cons.mpr (Or.inl rfl))
    have ih := expandD_words edit src R hR rows
      (fun y hy => hrows y (List.mem_cons.mpr (Or.inr hy)))
    have hdc := dcD_words edit src R x.2 hR hx
    have e1 : expandD edit src R (x :: rows) =
        ((dcD edit src R x.2).map fun t => (x.1, t)) ++ expandD edit src R rows := rfl
    have e2 : StaticErrataOracleIndex.expand edit (Desc.word src R) (rowWords src (x :: rows)) =
        ((StaticErrataOracleIndex.dc edit (Desc.word src R) (Desc.word src x.2)).map
          fun t => (x.1, t)) ++
        StaticErrataOracleIndex.expand edit (Desc.word src R) (rowWords src rows) := rfl
    rw [e1, e2, ← ih, ← hdc]
    simp [rowWords, List.map_append, List.map_map, Function.comp_def]

theorem expandD_ok (edit : Bool) (src : ℕ → List ℕ) (R : Desc) (m : ℕ) :
    ∀ rows : List (ℕ × Desc), (∀ x ∈ rows, Desc.Valid src x.2 ∧ x.2.length ≤ m) →
      (expandD edit src R rows).length ≤ 3 * rows.length ∧
      ∀ y ∈ expandD edit src R rows, Desc.Valid src y.2 ∧ y.2.length ≤ m + 2
  | [], _ => by simp [expandD]
  | x :: rows, h => by
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ih := expandD_ok edit src R m rows (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
    have hok := dcD_ok edit src R x.2 hx.1
    have e1 : expandD edit src R (x :: rows) =
        ((dcD edit src R x.2).map fun t => (x.1, t)) ++ expandD edit src R rows := rfl
    rw [e1]
    refine ⟨?_, ?_⟩
    · rw [List.length_append, List.length_map, List.length_cons]
      have h1 := hok.1
      have h2 := ih.1
      omega
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
        obtain ⟨hv, hl⟩ := hok.2 t ht
        have hxl := hx.2
        refine ⟨hv, ?_⟩
        show t.length ≤ m + 2
        omega
      · exact ih.2 y hy

end DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.DescLCE

theorem solution :
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R W : Desc), Desc.Valid src R → Desc.Valid src W →
    (dcD edit src R W).map (Desc.word src) =
      StaticErrataOracleIndex.dc edit (Desc.word src R) (Desc.word src W)) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R P : Desc), Desc.Valid src R → Desc.Valid src P →
    (pcD edit src R P).map (Desc.word src) =
      StaticErrataOracleIndex.pc edit (Desc.word src R) (Desc.word src P)) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R : Desc), Desc.Valid src R →
    ∀ rows : List (ℕ × Desc), (∀ x ∈ rows, Desc.Valid src x.2) →
      rowWords src (expandD edit src R rows) =
        StaticErrataOracleIndex.expand edit (Desc.word src R) (rowWords src rows)) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (R : Desc) (m : ℕ),
    ∀ rows : List (ℕ × Desc), (∀ x ∈ rows, Desc.Valid src x.2 ∧ x.2.length ≤ m) →
      (expandD edit src R rows).length ≤ 3 * rows.length ∧
      ∀ y ∈ expandD edit src R rows, Desc.Valid src y.2 ∧ y.2.length ≤ m + 2) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (ps : DescLCE.Path),
    (∀ p ∈ ps, Desc.Valid src p.2) → ∀ (hq hr : ℕ) (P W : Desc),
    P ∈ patsAlong (pcD edit src) ps [corpusDesc src hq] →
    W ∈ rowsAlong (dcD edit src) ps [corpusDesc src hr] →
    lceD src P W = lcp (Desc.word src P) (Desc.word src W) ∧
    (walkC src P W).cost.len = 0 ∧
    (walkC src P W).cost.lce + (walkC src P W).cost.letter ≤ 2 * ps.length + 2 ∧
    (walkC src P W).cost.iter ≤ 2 * ps.length + 2 ∧
    (walkC src P W).cost.outer ≤ 2 * patEdits ps + 1) ∧
  (∀ (edit : Bool) (src : ℕ → List ℕ) (ps : DescLCE.Path),
    (∀ p ∈ ps, Desc.Valid src p.2) → ∀ (h₁ h₂ : ℕ) (U V : Desc),
    U ∈ rowsAlong (dcD edit src) ps [corpusDesc src h₁] →
    V ∈ rowsAlong (dcD edit src) ps [corpusDesc src h₂] →
    lceD src U V = lcp (Desc.word src U) (Desc.word src V) ∧
    (walkC src U V).cost.len = 0 ∧
    (walkC src U V).cost.lce + (walkC src U V).cost.letter ≤ 4 * ps.length + 2 ∧
    (walkC src U V).cost.iter ≤ 4 * ps.length + 2 ∧
    (walkC src U V).cost.outer ≤ 2 * ps.length + 1) := by
  refine ⟨dcD_words, pcD_words, expandD_words, expandD_ok, ?_, ?_⟩
  · intro edit src ps hp hq hr P W hP hW
    obtain ⟨pv,wv,_,_,cost⟩ := lce_cost_along src _ _ (stepOK_dcD edit src)
      (stepOK_pcD edit src) ps hp hq hr P W hP hW
    exact ⟨d4_lce src P W pv wv, cost⟩
  · intro edit src ps hp h₁ h₂ U V hu hv
    have ok := stepOK_dcD edit src
    have uv := (rowsAlong_spec src _ ok ps hp h₁).2 U hu
    have vv := (rowsAlong_spec src _ ok ps hp h₂).2 V hv
    exact ⟨d4_lce src U V uv.1 vv.1,
      lce_cost_rows_along src _ ok ps hp h₁ h₂ U V hu hv⟩
