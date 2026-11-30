-- Prove2me | solution 1 for SPGT.S58.lemma_6_1_c10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:28.277738+00:00
-- url     : https://prove2.me/submissions/cae4555a-ae7f-4b1d-8eb7-6d54729d4719

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_2f.hex_1d.Def_SPGT_S61f
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

namespace SPGT.S61fC10

open StrongPerfectGraph.Main

variable {V : Type*}

theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp

theorem ip_ne {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l ≠ [] := h.1

theorem ip_nodup {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) : l.Nodup := h.2.1
theorem ip_drop {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ}
    (hk : k < l.length) : IsInducedPath G (l.drop k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h0
    have := congrArg List.length h0
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    have := hadj ⟨k + i, by omega⟩ ⟨k + j, by omega⟩
    simp only [List.get_eq_getElem, List.getElem_drop] at this ⊢
    rw [this]; omega

theorem ip_take {G : SimpleGraph V} {l : List V} (h : IsInducedPath G l) {k : ℕ} (hk : 0 < k) :
    IsInducedPath G (l.take k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · intro h0
    rw [List.take_eq_nil_iff] at h0
    rcases h0 with h0 | h0
    · omega
    · exact hne h0
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    have := hadj ⟨i, by omega⟩ ⟨j, by omega⟩
    simpa [List.getElem_take] using this

theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  obtain ⟨hne, hnd, hA⟩ := h
  have hpos : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨by simp, List.nodup_cons.mpr ⟨hw, hnd⟩, ?_⟩
  have key : ∀ i : ℕ, ∀ hi : i < l.length, (G.Adj w l[i] ↔ i = 0) := by
    intro i hi
    rw [hadj _ (List.getElem_mem hi), List.head?_eq_getElem?]
    constructor
    · intro h
      rw [List.getElem?_eq_getElem (by omega)] at h
      have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
      omega
    · intro h
      subst h
      rw [List.getElem?_eq_getElem (by omega)]
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem]
  rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩
  · simp
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [key j (by simp at hj; omega)]
    omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, key i (by simp at hi; omega)]
    omega
  · simp only [List.getElem_cons_succ]
    have := hA ⟨i, by simp at hi; omega⟩ ⟨j, by simp at hj; omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega


theorem ip_tail {G : SimpleGraph V} {a : V} {l : List V} (h : IsInducedPath G (a :: l))
    (hl : l ≠ []) : IsInducedPath G l := by
  have := ip_drop h (k := 1) (by simp; exact List.length_pos_iff.mpr hl)
  simpa using this

theorem tp_symm {G : SimpleGraph V} {P P' : List V} (h : SPGT.S61f.TrackPair G P P') :
    SPGT.S61f.TrackPair G P' P := by
  intro x hx z hz
  obtain ⟨h1, h2⟩ := h z hz x hx
  exact ⟨fun e => h1 e.symm, by rw [G.adj_comm, h2]; tauto⟩

theorem tp_mono {G : SimpleGraph V} {L L' T T' : List V} (h : SPGT.S61f.TrackPair G L L')
    (hT : T <+: L) (hT' : T' <+: L') (hne : T ≠ []) (hne' : T' ≠ []) :
    SPGT.S61f.TrackPair G T T' := by
  have e1 : T.head? = L.head? := by
    obtain ⟨u, rfl⟩ := hT
    cases T with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have e2 : T'.head? = L'.head? := by
    obtain ⟨u, rfl⟩ := hT'
    cases T' with
    | nil => exact absurd rfl hne'
    | cons _ _ => simp
  intro x hx z hz
  rw [e1, e2]
  exact h x (hT.subset hx) z (hT'.subset hz)

/-- Reverse-append of two track paths sharing only adjacency at their heads. -/
theorem ip_revapp {G : SimpleGraph V} (U : List V) : ∀ (a : V) (T' : List V),
    IsInducedPath G (a :: U) → IsInducedPath G T' → SPGT.S61f.TrackPair G (a :: U) T' →
    IsInducedPath G ((a :: U).reverse ++ T') := by
  induction U with
  | nil =>
    intro a T' _ hT' htp
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    refine ip_cons hT' (fun hm => (htp a (by simp) a hm).1 rfl) ?_
    intro x hx
    rw [(htp a (by simp) x hx).2]; simp
  | cons u U' ih =>
    intro a T' hT hT' htp
    have hnd := ip_nodup hT
    have hau : a ∉ u :: U' := (List.nodup_cons.mp hnd).1
    have hrw : (a :: u :: U').reverse ++ T' = (u :: U').reverse ++ (a :: T') := by simp
    rw [hrw]
    have haT' : a ∉ T' := fun hm => (htp a (by simp) a hm).1 rfl
    have hcons : IsInducedPath G (a :: T') := by
      refine ip_cons hT' haT' ?_
      intro x hx
      rw [(htp a (by simp) x hx).2]; simp
    refine ih u (a :: T') (ip_tail hT (by simp)) hcons ?_
    intro x hx z hz
    have hxa : x ≠ a := fun e => hau (e ▸ hx)
    rcases List.mem_cons.mp hz with rfl | hz
    · refine ⟨hxa, ?_⟩
      -- adjacency inside the path a :: u :: U'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hA := hT.2.2 ⟨0, by simp⟩ ⟨i + 1, by simp at hi ⊢; omega⟩
      simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ] at hA
      rw [G.adj_comm, hA]
      constructor
      · intro hh
        have : i = 0 := by omega
        subst this; simp
      · rintro ⟨h1, -⟩
        simp at h1
        have := (List.nodup_cons.mp hnd).2
        have hi0 : i = 0 := by
          by_contra hne
          have := (this.getElem_inj_iff (i := 0) (j := i) (hi := by simp) (hj := hi)).mp
            (by simpa using h1)
          omega
        omega
    · have h2 := htp x (List.mem_cons_of_mem _ hx) z hz
      refine ⟨h2.1, ?_⟩
      rw [h2.2]
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨h, -⟩; exact absurd h.symm hxa
      · rintro ⟨-, h⟩; exact absurd (h ▸ hz) haT'

theorem trunc (Xs : Set V) : ∀ L : List V, (∃ x ∈ L, x ∈ Xs) →
    ∃ T, T <+: L ∧ T ≠ [] ∧ (∀ x ∈ T.getLast?, x ∈ Xs) ∧ ∀ y ∈ T.dropLast, y ∉ Xs := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro hex
    by_cases hx : x ∈ Xs
    · exact ⟨[x], by simp, by simp, by simpa using hx, by simp⟩
    · have : ∃ y ∈ L, y ∈ Xs := by
        obtain ⟨y, hy, hyX⟩ := hex
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hyX hx
        · exact ⟨y, hy, hyX⟩
      obtain ⟨T, hT, hne, hl, hd⟩ := ih this
      refine ⟨x :: T, List.cons_prefix_cons.mpr ⟨rfl, hT⟩, by simp, ?_, ?_⟩
      · rw [List.getLast?_cons_of_ne_nil hne]; exact hl
      · rw [List.dropLast_cons_of_ne_nil hne]
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact hd y hy

theorem ip_prefix {G : SimpleGraph V} {L T : List V} (h : IsInducedPath G L) (hT : T <+: L)
    (hne : T ≠ []) : IsInducedPath G T := by
  rw [List.prefix_iff_eq_take] at hT
  rw [hT]
  exact ip_take h (List.length_pos_iff.mpr hne)

theorem core {G : SimpleGraph V} {A Xs : Set V} (h9 : SPGT.S61f.PenultProp G A Xs)
    (a a' s : V) (U U' U'' : List V)
    (hT : IsInducedPath G (a :: U)) (hT' : IsInducedPath G (a' :: U'))
    (hAT : ∀ x ∈ a :: U, x ∈ A) (hAT' : ∀ x ∈ a' :: U', x ∈ A) (hAS : ∀ x ∈ s :: U'', x ∈ A)
    (hl : ∀ x ∈ (a :: U).getLast?, x ∈ Xs) (hl' : ∀ x ∈ (a' :: U').getLast?, x ∈ Xs)
    (hl'' : ∀ x ∈ (s :: U'').getLast?, x ∈ Xs)
    (hd : ∀ y ∈ (a :: U).dropLast, y ∉ Xs) (hd' : ∀ y ∈ (a' :: U').dropLast, y ∉ Xs)
    (p12 : SPGT.S61f.TrackPair G (a :: U) (a' :: U'))
    (p13 : SPGT.S61f.TrackPair G (a :: U) (s :: U''))
    (p23 : SPGT.S61f.TrackPair G (a' :: U') (s :: U''))
    (hev : Even ((a :: U).length + (a' :: U').length)) :
    (a ∈ Xs ∧ a' ∈ Xs) ∨ (a ∈ Xs ∧ s ∈ Xs) ∨ (a' ∈ Xs ∧ s ∈ Xs) := by
  set T := a :: U with hTdef
  set T' := a' :: U' with hT'def
  have hTne : T ≠ [] := by simp [T]
  have hT'ne : T' ≠ [] := by simp [T']
  -- a ∈ Xs iff U = []
  have haX : U = [] → a ∈ Xs := fun h => hl a (by simp [T, h])
  have haX' : U' = [] → a' ∈ Xs := fun h => hl' a' (by simp [T', h])
  obtain ⟨x, hx⟩ : ∃ x, T.getLast? = some x := by
    cases h : T.getLast? with
    | none => simp [T] at h
    | some x => exact ⟨x, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x, T'.getLast? = some x := by
    cases h : T'.getLast? with
    | none => simp [T'] at h
    | some x => exact ⟨x, rfl⟩
  obtain ⟨f, hf⟩ : ∃ x, (s :: U'').getLast? = some x := by
    cases h : (s :: U'').getLast? with
    | none => simp at h
    | some x => exact ⟨x, rfl⟩
  have hfX : f ∈ Xs := hl'' f hf
  have hfS : f ∈ s :: U'' := List.mem_of_getLast? hf
  have hxT : x ∈ T := List.mem_of_getLast? hx
  have hx'T' : x' ∈ T' := List.mem_of_getLast? hx'
  by_cases hUU : U = [] ∧ U' = []
  · exact Or.inl ⟨haX hUU.1, haX' hUU.2⟩
  set Z := T.reverse ++ T' with hZdef
  have hZ : IsInducedPath G Z := ip_revapp U a T' hT hT' p12
  have hlen : Z.length = U.length + U'.length + 2 := by simp [Z, T, T']; omega
  have h4 : 4 ≤ Z.length := by
    have hev' : Even (U.length + U'.length + 2) := by
      have : T.length + T'.length = U.length + U'.length + 2 := by simp [T, T']; omega
      rw [← this]; exact hev
    have : U.length + U'.length ≠ 0 := by
      intro h0
      apply hUU
      constructor <;> apply List.eq_nil_of_length_eq_zero <;> omega
    rcases hev' with ⟨k, hk⟩
    omega
  have hZev : Even Z.length := by
    have : T.length + T'.length = U.length + U'.length + 2 := by simp [T, T']; omega
    rw [hlen, ← this]; exact hev
  have hZA : ∀ z ∈ Z, z ∈ A := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hAT z (List.mem_reverse.mp hz)
    · exact hAT' z hz
  have hZh : Z.head? = some x := by
    simp only [Z, List.head?_append, List.head?_reverse, hx, Option.some_or]
  have hZl : Z.getLast? = some x' := by
    simp only [Z]
    rw [List.getLast?_append_of_ne_nil _ hT'ne, hx']
  have hTd : T.dropLast ++ [x] = T := List.dropLast_append_getLast? x hx
  have hT'd : T'.dropLast ++ [x'] = T' := List.dropLast_append_getLast? x' hx'
  have hint : ∀ y ∈ Z.tail.dropLast, y ∉ Xs := by
    intro y hy
    have : y ∈ T.dropLast ∨ y ∈ T'.dropLast := by
      have hZ' : Z = x :: (T.dropLast.reverse ++ T'.dropLast ++ [x']) := by
        simp only [Z]
        conv_lhs => rw [← hTd, ← hT'd]
        simp
      rw [hZ'] at hy
      simp only [List.tail_cons] at hy
      rw [List.dropLast_concat] at hy
      simpa using hy
    rcases this with h | h
    · exact hd y h
    · exact hd' y h
  have mem2 : ∀ {l : List V} {z : V}, l.head? = some z → z ∈ l.take 2 := by
    intro l z h
    cases l with
    | nil => simp at h
    | cons w l => simp at h; subst h; simp
  rcases h9 Z hZ hZA h4 hZev (by rw [hZh]; simpa using hl x hx) (by rw [hZl]; simpa using hl' x' hx')
      hint f (hAS f hfS) hfX with hc | hc
  · have hfx := hc x (mem2 hZh)
    obtain ⟨hne, hiff⟩ := p13 x hxT f hfS
    have hadj : G.Adj x f := by
      rcases hfx with h | h
      · exact absurd h.symm hne
      · exact h.symm
    obtain ⟨h1, h2⟩ := hiff.mp hadj
    simp only [T, List.head?_cons, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact Or.inr (Or.inl ⟨hl _ hx, hfX⟩)
  · have hrev : Z.reverse.head? = some x' := by rw [List.head?_reverse, hZl]
    have hfx := hc x' (mem2 hrev)
    obtain ⟨hne, hiff⟩ := p23 x' hx'T' f hfS
    have hadj : G.Adj x' f := by
      rcases hfx with h | h
      · exact absurd h.symm hne
      · exact h.symm
    obtain ⟨h1, h2⟩ := hiff.mp hadj
    simp only [T', List.head?_cons, Option.some.injEq] at h1 h2
    subst h1; subst h2
    exact Or.inr (Or.inr ⟨hl' _ hx', hfX⟩)


theorem trunc' {G : SimpleGraph V} {A Xs : Set V} (a : V) (P : List V)
    (hP : IsInducedPath G (a :: P)) (hA : ∀ x ∈ a :: P, x ∈ A) (hX : ∃ x ∈ a :: P, x ∈ Xs) :
    ∃ U, (a :: U) <+: (a :: P) ∧ IsInducedPath G (a :: U) ∧ (∀ x ∈ a :: U, x ∈ A) ∧
      (∀ x ∈ (a :: U).getLast?, x ∈ Xs) ∧ ∀ y ∈ (a :: U).dropLast, y ∉ Xs := by
  obtain ⟨T, hT, hne, hl, hd⟩ := trunc Xs (a :: P) hX
  obtain ⟨U, rfl⟩ : ∃ U, T = a :: U := by
    cases T with
    | nil => exact absurd rfl hne
    | cons b U =>
      exact ⟨U, by rw [(List.cons_prefix_cons.mp hT).1]⟩
  exact ⟨U, hT, ip_prefix hP hT hne, fun x hx => hA x (hT.subset hx), hl, hd⟩

end SPGT.S61fC10

open StrongPerfectGraph.Main SPGT.S61fC10

theorem solution {V : Type*} (G : SimpleGraph V) (A Xs : Set V)
    (h9 : SPGT.S61f.PenultProp G A Xs) (a₁ a₂ a₃ : V) (P₁ P₂ P₃ : List V)
    (hP₁ : IsInducedPath G (a₁ :: P₁)) (hP₂ : IsInducedPath G (a₂ :: P₂))
    (hP₃ : IsInducedPath G (a₃ :: P₃))
    (hA₁ : ∀ x ∈ a₁ :: P₁, x ∈ A) (hA₂ : ∀ x ∈ a₂ :: P₂, x ∈ A) (hA₃ : ∀ x ∈ a₃ :: P₃, x ∈ A)
    (hX₁ : ∃ x ∈ a₁ :: P₁, x ∈ Xs) (hX₂ : ∃ x ∈ a₂ :: P₂, x ∈ Xs) (hX₃ : ∃ x ∈ a₃ :: P₃, x ∈ Xs)
    (h₁₂ : SPGT.S61f.TrackPair G (a₁ :: P₁) (a₂ :: P₂))
    (h₁₃ : SPGT.S61f.TrackPair G (a₁ :: P₁) (a₃ :: P₃))
    (h₂₃ : SPGT.S61f.TrackPair G (a₂ :: P₂) (a₃ :: P₃)) :
    (a₁ ∈ Xs ∧ a₂ ∈ Xs) ∨ (a₁ ∈ Xs ∧ a₃ ∈ Xs) ∨ (a₂ ∈ Xs ∧ a₃ ∈ Xs) := by
  obtain ⟨U₁, p₁, i₁, A₁, l₁, d₁⟩ := trunc' a₁ P₁ hP₁ hA₁ hX₁
  obtain ⟨U₂, p₂, i₂, A₂, l₂, d₂⟩ := trunc' a₂ P₂ hP₂ hA₂ hX₂
  obtain ⟨U₃, p₃, i₃, A₃, l₃, d₃⟩ := trunc' a₃ P₃ hP₃ hA₃ hX₃
  have t₁₂ := tp_mono h₁₂ p₁ p₂ (by simp) (by simp)
  have t₁₃ := tp_mono h₁₃ p₁ p₃ (by simp) (by simp)
  have t₂₃ := tp_mono h₂₃ p₂ p₃ (by simp) (by simp)
  rcases Nat.even_or_odd (a₁ :: U₁).length with e₁ | e₁ <;>
    rcases Nat.even_or_odd (a₂ :: U₂).length with e₂ | e₂ <;>
    rcases Nat.even_or_odd (a₃ :: U₃).length with e₃ | e₃
  all_goals first
    | (have := core h9 a₁ a₂ a₃ U₁ U₂ U₃ i₁ i₂ A₁ A₂ A₃ l₁ l₂ l₃ d₁ d₂ t₁₂ t₁₃ t₂₃
          (by first | exact Even.add e₁ e₂ | exact Odd.add_odd e₁ e₂)
       tauto)
    | (have := core h9 a₁ a₃ a₂ U₁ U₃ U₂ i₁ i₃ A₁ A₃ A₂ l₁ l₃ l₂ d₁ d₃ t₁₃ t₁₂ (tp_symm t₂₃)
          (by first | exact Even.add e₁ e₃ | exact Odd.add_odd e₁ e₃)
       tauto)
    | (have := core h9 a₂ a₃ a₁ U₂ U₃ U₁ i₂ i₃ A₂ A₃ A₁ l₂ l₃ l₁ d₂ d₃ t₂₃ (tp_symm t₁₂)
          (tp_symm t₁₃) (by first | exact Even.add e₂ e₃ | exact Odd.add_odd e₂ e₃)
       tauto)
