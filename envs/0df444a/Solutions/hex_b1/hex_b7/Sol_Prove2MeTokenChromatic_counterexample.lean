-- Prove2me | solution 1 for Prove2MeTokenChromatic.counterexample
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-02T16:56:50.961646+00:00
-- url     : https://prove2.me/submissions/a42bd82c-7210-4b3a-bcd8-3ddf746f71c0

import Definitions.hex_1f.hex_9f.Def_Prove2MeTokenChromatic

open Prove2MeTokenChromatic

open scoped BigOperators

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 0
set_option maxRecDepth 100000

def edgeList : List (Fin 11 × Fin 11) := [(0, 3), (3, 4), (6, 9), (5, 6), (2, 6), (0, 8), (3, 8), (8, 9), (5, 9), (4, 7), (2, 10), (2, 5), (3, 7), (1, 2), (4, 10), (5, 10), (0, 7), (3, 10), (4, 5), (7, 8), (1, 8), (7, 10), (2, 4), (1, 9), (1, 5), (0, 4), (1, 6), (0, 10), (2, 9), (6, 8)]

def Gr : SimpleGraph (Fin 11) where
  Adj a b := (a, b) ∈ edgeList ∨ (b, a) ∈ edgeList
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel Gr.Adj := fun a b => inferInstanceAs (Decidable ((a, b) ∈ edgeList ∨ (b, a) ∈ edgeList))

theorem noCol5 : ∀ c2 : Fin 5, ∀ c4 : Fin 5, c4 ≠ c2 → ∀ c5 : Fin 5, c5 ≠ c2 → c5 ≠ c4 → ∀ c10 : Fin 5, c10 ≠ c2 → c10 ≠ c4 → c10 ≠ c5 → ∀ c0 : Fin 5, c0 ≠ c4 → c0 ≠ c10 → ∀ c3 : Fin 5, c3 ≠ c4 → c3 ≠ c10 → c3 ≠ c0 → ∀ c7 : Fin 5, c7 ≠ c4 → c7 ≠ c10 → c7 ≠ c0 → c7 ≠ c3 → ∀ c8 : Fin 5, c8 ≠ c0 → c8 ≠ c3 → c8 ≠ c7 → ∀ c1 : Fin 5, c1 ≠ c2 → c1 ≠ c5 → c1 ≠ c8 → ∀ c6 : Fin 5, c6 ≠ c2 → c6 ≠ c5 → c6 ≠ c8 → c6 ≠ c1 → ∀ c9 : Fin 5, c9 ≠ c2 → c9 ≠ c5 → c9 ≠ c8 → c9 ≠ c1 → c9 ≠ c6 → False := by decide

def col6 : Fin 11 → Fin 6 := fun i => ([0, 3, 0, 1, 2, 1, 4, 3, 2, 5, 4] : List (Fin 6)).getD i.val 0

def tbl : List (ℕ × Fin 5) := [(3, 0), (5, 1), (9, 2), (17, 0), (33, 2), (65, 3), (129, 4), (257, 1), (513, 4), (1025, 3), (6, 0), (10, 4), (18, 3), (34, 4), (66, 3), (130, 1), (258, 2), (514, 1), (1026, 2), (12, 0), (20, 4), (36, 2), (68, 1), (132, 2), (260, 3), (516, 4), (1028, 3), (24, 1), (40, 3), (72, 1), (136, 0), (264, 3), (520, 2), (1032, 4), (48, 1), (80, 2), (144, 3), (272, 4), (528, 0), (1040, 2), (96, 0), (160, 4), (288, 1), (544, 3), (1056, 0), (192, 0), (320, 4), (576, 2), (1088, 4), (384, 2), (640, 3), (1152, 1), (768, 0), (1280, 0), (1536, 1)]

instance (S T : Tokens (Fin 11)) : Decidable ((tokenGraph Gr).Adj S T) := inferInstanceAs (Decidable (∃ u v : Fin 11, S.val \ T.val = {u} ∧ T.val \ S.val = {v} ∧ Gr.Adj u v))

def cl : Fin 5 → Tokens (Fin 11) := ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 6}, by decide⟩, ⟨{0, 9}, by decide⟩]

def tcol (S : Tokens (Fin 11)) : Fin 5 := ((tbl.lookup (∑ x ∈ S.val, 2 ^ x.val)).getD 0)

theorem tcol_pair (w u : Fin 11) : ∀ (h : w ≠ u), tcol ⟨{w, u}, by simp [h]⟩ = (tbl.lookup (2 ^ w.val + 2 ^ u.val)).getD 0 := by
  intro h
  simp [tcol, Finset.sum_pair h]

theorem tcol_ok : ∀ w u v : Fin 11, w ≠ u → w ≠ v → Gr.Adj u v → (tbl.lookup (2 ^ w.val + 2 ^ u.val)).getD 0 ≠ (tbl.lookup (2 ^ w.val + 2 ^ v.val)).getD 0 := by decide

theorem adj_form (S T : Tokens (Fin 11)) (h : (tokenGraph Gr).Adj S T) :
    ∃ w u v : Fin 11, w ≠ u ∧ w ≠ v ∧ Gr.Adj u v ∧ S.val = {w, u} ∧ T.val = {w, v} := by
  obtain ⟨u, v, hu, hv, hadj⟩ := h
  have hS := S.property
  have hT := T.property
  have hu' : u ∈ S.val := by
    have : u ∈ S.val \ T.val := by rw [hu]; simp
    exact (Finset.mem_sdiff.mp this).1
  have hv' : v ∈ T.val := by
    have : v ∈ T.val \ S.val := by rw [hv]; simp
    exact (Finset.mem_sdiff.mp this).1
  have huT : u ∉ T.val := by
    have : u ∈ S.val \ T.val := by rw [hu]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hvS : v ∉ S.val := by
    have : v ∈ T.val \ S.val := by rw [hv]; simp
    exact (Finset.mem_sdiff.mp this).2
  have hS2 : (S.val.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu', hS]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hS2
  have hwS : w ∈ S.val := by
    have : w ∈ S.val.erase u := by rw [hw]; simp
    exact Finset.mem_of_mem_erase this
  have hwu : w ≠ u := by
    have : w ∈ S.val.erase u := by rw [hw]; simp
    exact Finset.ne_of_mem_erase this
  have hSeq : S.val = {w, u} := by
    ext x
    constructor
    · intro hx
      by_cases hxu : x = u
      · simp [hxu]
      · have : x ∈ S.val.erase u := Finset.mem_erase.mpr ⟨hxu, hx⟩
        rw [hw] at this
        simp at this
        simp [this]
    · intro hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hwS
      · exact hu'
  have hwT : w ∈ T.val := by
    by_contra hwT
    have : w ∈ S.val \ T.val := Finset.mem_sdiff.mpr ⟨hwS, hwT⟩
    rw [hu] at this
    simp at this
    exact hwu this
  have hT2 : (T.val.erase w).card = 1 := by rw [Finset.card_erase_of_mem hwT, hT]
  obtain ⟨v', hv2⟩ := Finset.card_eq_one.mp hT2
  have hv'v : v' = v := by
    have h1 : v ∈ T.val.erase w := Finset.mem_erase.mpr ⟨by rintro rfl; exact hvS hwS, hv'⟩
    rw [hv2] at h1
    simp at h1
    exact h1.symm
  subst hv'v
  have hTeq : T.val = {w, v'} := by
    ext x
    constructor
    · intro hx
      by_cases hxw : x = w
      · simp [hxw]
      · have : x ∈ T.val.erase w := Finset.mem_erase.mpr ⟨hxw, hx⟩
        rw [hv2] at this
        simp at this
        simp [this]
    · intro hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hwT
      · exact hv'
  refine ⟨w, u, v', hwu, ?_, hadj, hSeq, hTeq⟩
  rintro rfl
  exact hvS hwS

theorem Prove2MeTokenChromatic.counterexample  :
    ∃ G : SimpleGraph (Fin 11), G.chromaticNumber = 6 ∧ (tokenGraph G).chromaticNumber = 5 := by
  refine ⟨Gr, ?_, ?_⟩
  · apply le_antisymm
    · have hc : Gr.Colorable 6 := ⟨SimpleGraph.Coloring.mk col6 (by
        have : ∀ a b : Fin 11, Gr.Adj a b → col6 a ≠ col6 b := by decide
        intro a b h
        exact this a b h)⟩
      exact_mod_cast hc.chromaticNumber_le
    · by_contra hlt
      rw [not_le] at hlt
      have hc : Gr.Colorable 5 := by
        have h6 : Gr.chromaticNumber < ((5 : ℕ) : ℕ∞) + 1 := by
          have : ((5 : ℕ) : ℕ∞) + 1 = 6 := by norm_num
          rw [this]; exact hlt
        exact SimpleGraph.chromaticNumber_le_iff_colorable.mp (ENat.lt_add_one_iff (by simp) |>.mp h6)
      obtain ⟨C⟩ := hc
      exact noCol5 (C 2) (C 4) (fun h => C.valid (show Gr.Adj 4 2 by decide) h) (C 5) (fun h => C.valid (show Gr.Adj 5 2 by decide) h) (fun h => C.valid (show Gr.Adj 5 4 by decide) h) (C 10) (fun h => C.valid (show Gr.Adj 10 2 by decide) h) (fun h => C.valid (show Gr.Adj 10 4 by decide) h) (fun h => C.valid (show Gr.Adj 10 5 by decide) h) (C 0) (fun h => C.valid (show Gr.Adj 0 4 by decide) h) (fun h => C.valid (show Gr.Adj 0 10 by decide) h) (C 3) (fun h => C.valid (show Gr.Adj 3 4 by decide) h) (fun h => C.valid (show Gr.Adj 3 10 by decide) h) (fun h => C.valid (show Gr.Adj 3 0 by decide) h) (C 7) (fun h => C.valid (show Gr.Adj 7 4 by decide) h) (fun h => C.valid (show Gr.Adj 7 10 by decide) h) (fun h => C.valid (show Gr.Adj 7 0 by decide) h) (fun h => C.valid (show Gr.Adj 7 3 by decide) h) (C 8) (fun h => C.valid (show Gr.Adj 8 0 by decide) h) (fun h => C.valid (show Gr.Adj 8 3 by decide) h) (fun h => C.valid (show Gr.Adj 8 7 by decide) h) (C 1) (fun h => C.valid (show Gr.Adj 1 2 by decide) h) (fun h => C.valid (show Gr.Adj 1 5 by decide) h) (fun h => C.valid (show Gr.Adj 1 8 by decide) h) (C 6) (fun h => C.valid (show Gr.Adj 6 2 by decide) h) (fun h => C.valid (show Gr.Adj 6 5 by decide) h) (fun h => C.valid (show Gr.Adj 6 8 by decide) h) (fun h => C.valid (show Gr.Adj 6 1 by decide) h) (C 9) (fun h => C.valid (show Gr.Adj 9 2 by decide) h) (fun h => C.valid (show Gr.Adj 9 5 by decide) h) (fun h => C.valid (show Gr.Adj 9 8 by decide) h) (fun h => C.valid (show Gr.Adj 9 1 by decide) h) (fun h => C.valid (show Gr.Adj 9 6 by decide) h)
  · apply le_antisymm
    · have hc : (tokenGraph Gr).Colorable 5 := ⟨SimpleGraph.Coloring.mk tcol (by
        intro S T h
        obtain ⟨w, u, v, hwu, hwv, huv, hS, hT⟩ := adj_form S T h
        have e1 : S = ⟨{w, u}, by simp [hwu]⟩ := Subtype.ext hS
        have e2 : T = ⟨{w, v}, by simp [hwv]⟩ := Subtype.ext hT
        rw [e1, e2, tcol_pair w u hwu, tcol_pair w v hwv]
        exact tcol_ok w u v hwu hwv huv)⟩
      exact_mod_cast hc.chromaticNumber_le
    · have hf : Pairwise fun i j : Fin 5 => (tokenGraph Gr).Adj (cl i) (cl j) := by
        have : ∀ i j : Fin 5, i ≠ j → (tokenGraph Gr).Adj (cl i) (cl j) := by decide
        exact this
      have := SimpleGraph.le_chromaticNumber_of_pairwise_adj (G := tokenGraph Gr) (n := 5) (by simp) cl hf
      exact_mod_cast this


-- Platform entry point: restates the target verbatim.
theorem _root_.solution  :
    ∃ G : SimpleGraph (Fin 11), G.chromaticNumber = 6 ∧ (tokenGraph G).chromaticNumber = 5 := by
  apply @Prove2MeTokenChromatic.counterexample <;> assumption
