-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.gallai_terminal_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:40.955881+00:00
-- url     : https://prove2.me/submissions/c5ebc673-4011-4c98-9d7d-0591bce4992c

import Definitions.hex_46.hex_26.Def_ThinningSprinkling306_ToughCycles_Paths
import Theorems.hex_47.hex_18.Thm_BergeMatching_exists_tutte_berge

open ThinningSprinkling306.ToughCycles

namespace GalAux

variable {n : ℕ}

def proj : Fin n ⊕ Fin n → Fin n
  | .inl v => v
  | .inr v => v

def IsReal (A : Finset (Fin n)) : Fin n ⊕ Fin n → Prop
  | .inl _ => True
  | .inr v => v ∉ A

def star (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := x ≠ y ∧ IsReal A x ∧ IsReal A y ∧ (proj x = proj y ∨ G.Adj (proj x) (proj y))
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ =>
    ⟨h1.symm, h3, h2, h4.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def MSet (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (E : Finset (Sym2 (Fin n ⊕ Fin n))) : Prop :=
  (∀ e ∈ E, e ∈ (star G A).edgeSet) ∧
    (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ x, x ∈ e → x ∉ e')

lemma proj_eq_iff (x : Fin n ⊕ Fin n) (v : Fin n) :
    proj x = v ↔ x = .inl v ∨ x = .inr v := by
  cases x <;> simp [proj]

lemma walk_adj_of_mem {H : SimpleGraph (Fin n)} {v : Fin n} :
    ∀ {p q : Fin n} (w : H.Walk p q), 0 < w.length → v ∈ w.support → ∃ x, H.Adj v x
  | _, _, .nil, h, _ => by simp at h
  | p, q, .cons h w, _, hv => by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨_, h⟩
    · cases w with
      | nil =>
        simp at hv; subst hv; exact ⟨_, h.symm⟩
      | cons h' w' => exact walk_adj_of_mem (.cons h' w') (by simp) hv

lemma walk_transfer {G H : SimpleGraph (Fin n)} {v a b : Fin n}
    (hH : ∀ p q, H.Adj p q → G.Adj p q ∨ (s(p, q) = s(a, b) ∧ G.Adj v a ∧ G.Adj v b)) :
    ∀ {p q : Fin n} (w : H.Walk p q), w.IsPath → v ∉ w.support →
      ∃ w' : G.Walk p q, w'.IsPath ∧ w.length ≤ w'.length ∧
        (∀ x ∈ w'.support, x ∈ w.support ∨ x = v) ∧
        (v ∈ w'.support → a ∈ w.support ∧ b ∈ w.support)
  | _, _, .nil, _, hv => ⟨.nil, by simp, le_rfl, by simp, by
      intro h; simp at h; exact absurd (h ▸ (by simp : v ∈ (SimpleGraph.Walk.nil : H.Walk v v).support)) hv⟩
  | p, q, .cons (v := r) h w, hp, hv => by
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hv
    obtain ⟨w', hw'p, hlen, hsup, hvv⟩ := walk_transfer hH w hp.1 hv.2
    have hrw : r ∈ w.support := w.start_mem_support
    rcases hH _ _ h with hg | ⟨he, hva, hvb⟩
    · refine ⟨.cons hg w', ?_, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨hw'p, fun hm => ?_⟩
        rcases hsup _ hm with h1 | h1
        · exact hp.2 h1
        · exact hv.1 h1.symm
      · simp; omega
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (Or.inl hx)
        · rcases hsup x hx with h1 | h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1
      · intro hm
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hm ⊢
        rcases hm with hm | hm
        · exact absurd hm hv.1
        · obtain ⟨h1, h2⟩ := hvv hm
          exact ⟨Or.inr h1, Or.inr h2⟩
    · have hab : (p = a ∧ r = b) ∨ (p = b ∧ r = a) := by
        rcases Sym2.eq_iff.1 he with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1
      have hpv : G.Adj p v := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hva.symm
        · exact hvb.symm
      have hvr : G.Adj v r := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvb
        · exact hva
      have hvw' : v ∉ w'.support := by
        intro hm
        obtain ⟨h1, h2⟩ := hvv hm
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp.2 h1
        · exact hp.2 h2
      refine ⟨.cons hpv (.cons hvr w'), ?_, ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
        refine ⟨⟨hw'p, hvw'⟩, ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
        refine ⟨fun h1 => hv.1 h1.symm, fun hm => ?_⟩
        rcases hsup _ hm with h1 | h1
        · exact hp.2 h1
        · exact hv.1 h1.symm
      · simp; omega
      · intro x hx
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
        rcases hx with hx | hx | hx
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
        · rcases hsup x hx with h1 | h1
          · exact Or.inl (Or.inr h1)
          · exact Or.inr h1
      · intro _
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Or.inl rfl, Or.inr hrw⟩
        · exact ⟨Or.inr hrw, Or.inl rfl⟩

lemma packing_transfer {G H : SimpleGraph (Fin n)} {A : Finset (Fin n)} {v a b : Fin n} {k : ℕ}
    (hH : ∀ p q, H.Adj p q → G.Adj p q ∨ (s(p, q) = s(a, b) ∧ G.Adj v a ∧ G.Adj v b))
    (hv : ∀ w, ¬ H.Adj v w)
    (hP : HasTerminalPacking H (insert v A) k) : HasTerminalPacking G A k := by
  classical
  obtain ⟨P, hT, hD⟩ := hP
  have hnv : ∀ i, v ∉ (P i).walk.support := by
    intro i hm
    obtain ⟨x, hx⟩ := walk_adj_of_mem (P i).walk (by have := (hT i).1; omega) hm
    exact hv x hx
  have key : ∀ i, ∃ w' : G.Walk (P i).first (P i).last, w'.IsPath ∧
      (P i).walk.length ≤ w'.length ∧
      (∀ x ∈ w'.support, x ∈ (P i).walk.support ∨ x = v) ∧
      (v ∈ w'.support → a ∈ (P i).walk.support ∧ b ∈ (P i).walk.support) :=
    fun i => walk_transfer hH (P i).walk (P i).isPath (hnv i)
  choose w' hw'p hlen hsup hvv using key
  refine ⟨fun i => ⟨(P i).first, (P i).last, w' i, hw'p i⟩, fun i => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hT i
    refine ⟨le_trans h1 (hlen i), ?_, ?_⟩
    · rcases Finset.mem_insert.1 h2 with h | h
      · exact absurd (h ▸ (P i).walk.start_mem_support) (hnv i)
      · exact h
    · rcases Finset.mem_insert.1 h3 with h | h
      · exact absurd (h ▸ (P i).walk.end_mem_support) (hnv i)
      · exact h
  · intro i j hij
    have hd := hD i j hij
    rw [Finset.disjoint_left] at hd ⊢
    intro x hxi hxj
    simp only [Path.vertices, List.mem_toFinset] at hxi hxj hd
    rcases hsup i x hxi with h1 | h1 <;> rcases hsup j x hxj with h2 | h2
    · exact hd h1 h2
    · subst h2; exact hnv i h1
    · subst h1; exact hnv j h2
    · subst h1
      exact hd (hvv i hxi).1 (hvv j hxj).1

lemma base_case {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} (hA : Finset.univ \ A = ∅)
    {E : Finset (Sym2 (Fin n ⊕ Fin n))} (hE : MSet G A E) {k : ℕ} (hk : k ≤ E.card) :
    HasTerminalPacking G A k := by
  classical
  have hAall : ∀ v, v ∈ A := by
    intro v; by_contra h
    have : v ∈ Finset.univ \ A := by simp [h]
    rw [hA] at this; simp at this
  have hedge : ∀ e ∈ E, ∃ u w, e = s(Sum.inl u, Sum.inl w) ∧ G.Adj u w := by
    intro e he
    have h := hE.1 e he
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet] at h
      obtain ⟨hne, hx, hy, hadj⟩ := h
      cases x with
      | inr u => exact absurd (hAall u) hx
      | inl u =>
        cases y with
        | inr w => exact absurd (hAall w) hy
        | inl w =>
          refine ⟨u, w, rfl, ?_⟩
          rcases hadj with h1 | h1
          · exact absurd (by simp [proj] at h1; rw [h1]) hne
          · exact h1
  let g : Fin k → E := fun i => E.equivFin.symm (Fin.castLE hk i)
  have hg : Function.Injective g := by
    intro i j hij
    have := E.equivFin.symm.injective hij
    exact Fin.castLE_injective hk this
  have key : ∀ i, ∃ u w, (g i).1 = s(Sum.inl u, Sum.inl w) ∧ G.Adj u w :=
    fun i => hedge _ (g i).2
  choose u w he hadj using key
  refine ⟨fun i => ⟨u i, w i, .cons (hadj i) .nil, by
    rw [SimpleGraph.Walk.cons_isPath_iff]; simp [(hadj i).ne]⟩, fun i => ⟨by simp, hAall _, hAall _⟩,
    ?_⟩
  intro i j hij
  rw [Finset.disjoint_left]
  intro z hzi hzj
  simp only [Path.vertices, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
    List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
    Finset.mem_singleton] at hzi hzj
  have hne : (g i).1 ≠ (g j).1 := fun h => hij (hg (Subtype.ext h))
  have hzi' : (Sum.inl z : Fin n ⊕ Fin n) ∈ (g i).1 := by
    rw [he i]; rcases hzi with rfl | rfl <;> simp
  have hzj' : (Sum.inl z : Fin n ⊕ Fin n) ∈ (g j).1 := by
    rw [he j]; rcases hzj with rfl | rfl <;> simp
  exact hE.2 _ (g i).2 _ (g j).2 hne _ hzi' hzj'

/-- The graph G with v isolated and an extra edge ab. -/
def G2 (G : SimpleGraph (Fin n)) (v a b : Fin n) : SimpleGraph (Fin n) where
  Adj p q := (G.Adj p q ∧ p ≠ v ∧ q ≠ v) ∨ (p ≠ q ∧ s(p, q) = s(a, b))
  symm := ⟨fun p q h => h.elim (fun ⟨h1, h2, h3⟩ => Or.inl ⟨h1.symm, h3, h2⟩)
    (fun ⟨h1, h2⟩ => Or.inr ⟨h1.symm, by rw [Sym2.eq_swap]; exact h2⟩)⟩
  loopless := ⟨fun p h => h.elim (fun ⟨h1, _⟩ => G.loopless.irrefl p h1) (fun ⟨h1, _⟩ => h1 rfl)⟩

lemma old_edge {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {v a b : Fin n}
    {x y : Fin n ⊕ Fin n} (h : (star G A).Adj x y)
    (hx : x ≠ .inl v ∧ x ≠ .inr v) (hy : y ≠ .inl v ∧ y ≠ .inr v) :
    (star (G2 G v a b) (insert v A)).Adj x y := by
  obtain ⟨hne, hxr, hyr, hadj⟩ := h
  have hpx : proj x ≠ v := fun h => by rcases (proj_eq_iff x v).1 h with h | h <;> simp_all
  have hpy : proj y ≠ v := fun h => by rcases (proj_eq_iff y v).1 h with h | h <;> simp_all
  refine ⟨hne, ?_, ?_, ?_⟩
  · cases x with
    | inl u => trivial
    | inr u => simp only [IsReal, Finset.mem_insert, not_or] at hxr ⊢; exact ⟨hpx, hxr⟩
  · cases y with
    | inl u => trivial
    | inr u => simp only [IsReal, Finset.mem_insert, not_or] at hyr ⊢; exact ⟨hpy, hyr⟩
  · rcases hadj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, hpx, hpy⟩)

lemma card_sdiff_insert {A : Finset (Fin n)} {v : Fin n} (hv : v ∉ A) :
    (Finset.univ \ insert v A).card + 1 = (Finset.univ \ A).card := by
  have : Finset.univ \ A = insert v (Finset.univ \ insert v A) := by
    ext x; by_cases hx : x = v <;> simp [hx, hv]
  rw [this, Finset.card_insert_of_notMem (by simp)]

lemma extract (k : ℕ) : ∀ (m : ℕ) (G : SimpleGraph (Fin n)) (A : Finset (Fin n)),
    (Finset.univ \ A).card = m → ∀ E, MSet G A E → m + k ≤ E.card →
      HasTerminalPacking G A k := by
  classical
  intro m
  induction m with
  | zero =>
    intro G A hA E hE hk
    exact base_case (Finset.card_eq_zero.1 hA) hE (by omega)
  | succ m ih =>
    intro G A hA E hE hk
    obtain ⟨v, hv⟩ : (Finset.univ \ A).Nonempty := Finset.card_pos.1 (by omega)
    have hvA : v ∉ A := by simpa using hv
    have hA1 : (Finset.univ \ insert v A).card = m := by
      have := card_sdiff_insert hvA; omega
    by_cases hcase : ∃ x y, s(Sum.inl v, x) ∈ E ∧ s(Sum.inr v, y) ∈ E ∧ x ≠ Sum.inr v
    · obtain ⟨x, y, hx, hy, hxne⟩ := hcase
      set e1 : Sym2 (Fin n ⊕ Fin n) := s(Sum.inl v, x)
      set e2 : Sym2 (Fin n ⊕ Fin n) := s(Sum.inr v, y)
      have he12 : e1 ≠ e2 := by
        intro h
        have : (Sum.inr v : Fin n ⊕ Fin n) ∈ e1 := by rw [h]; simp [e2]
        simp [e1] at this; exact hxne this.symm
      have hdisj := hE.2
      have hxadj : (star G A).Adj (Sum.inl v) x := (hE.1 e1 hx)
      have hyadj : (star G A).Adj (Sum.inr v) y := (hE.1 e2 hy)
      have hyl : y ≠ Sum.inl v := by
        intro h
        exact hdisj e1 hx e2 hy he12 (Sum.inl v) (by simp [e1]) (by simp [e2, h])
      have hxl : x ≠ Sum.inl v := fun h => hxadj.1 h.symm
      have hyr : y ≠ Sum.inr v := fun h => hyadj.1 h.symm
      have hxy : x ≠ y := by
        intro h
        exact hdisj e1 hx e2 hy he12 x (by simp [e1]) (by simp [e2, h])
      have hpx : proj x ≠ v := fun h => by
        rcases (proj_eq_iff x v).1 h with h | h
        · exact hxl h
        · exact hxne h
      have hpy : proj y ≠ v := fun h => by
        rcases (proj_eq_iff y v).1 h with h | h
        · exact hyl h
        · exact hyr h
      have hGa : G.Adj v (proj x) := by
        rcases hxadj.2.2.2 with h | h
        · exact absurd h.symm hpx
        · exact h
      have hGb : G.Adj v (proj y) := by
        rcases hyadj.2.2.2 with h | h
        · exact absurd h.symm hpy
        · exact h
      set a := proj x
      set b := proj y
      set E' := (E.erase e1).erase e2
      set f : Sym2 (Fin n ⊕ Fin n) := s(x, y)
      -- edges of E' avoid copies of v, x and y
      have hE'av : ∀ e ∈ E', ∀ z, z ∈ e → z ≠ Sum.inl v ∧ z ≠ Sum.inr v ∧ z ≠ x ∧ z ≠ y := by
        intro e he z hz
        simp only [E', Finset.mem_erase] at he
        obtain ⟨hne2, hne1, heE⟩ := he
        refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
        · exact hdisj e heE e1 hx hne1 _ hz (by simp [e1])
        · exact hdisj e heE e2 hy hne2 _ hz (by simp [e2])
        · exact hdisj e heE e1 hx hne1 _ hz (by simp [e1])
        · exact hdisj e heE e2 hy hne2 _ hz (by simp [e2])
      have hfE' : f ∉ E' := fun h => (hE'av f h x (by simp [f])).2.2.1 rfl
      have hcard' : E'.card + 2 = E.card := by
        have h1 := Finset.card_erase_of_mem hx
        have h2 : e2 ∈ E.erase e1 := Finset.mem_erase.2 ⟨he12.symm, hy⟩
        have h3 := Finset.card_erase_of_mem h2
        have : 1 ≤ E.card := Finset.card_pos.2 ⟨_, hx⟩
        have : 1 ≤ (E.erase e1).card := Finset.card_pos.2 ⟨_, h2⟩
        simp only [E']; omega
      set E2 := insert f E'
      have hcard2 : E2.card + 1 = E.card := by
        simp only [E2]; rw [Finset.card_insert_of_notMem hfE']; omega
      have hxreal : IsReal (insert v A) x := by
        have := hxadj.2.2.1
        cases x with
        | inl u => trivial
        | inr u =>
          simp only [IsReal, Finset.mem_insert, not_or] at this ⊢
          exact ⟨fun h => hpx (by simp [a, proj, h]), this⟩
      have hyreal : IsReal (insert v A) y := by
        have := hyadj.2.2.1
        cases y with
        | inl u => trivial
        | inr u =>
          simp only [IsReal, Finset.mem_insert, not_or] at this ⊢
          exact ⟨fun h => hpy (by simp [b, proj, h]), this⟩
      have hM2 : MSet (G2 G v a b) (insert v A) E2 := by
        refine ⟨?_, ?_⟩
        · intro e he
          rcases Finset.mem_insert.1 he with rfl | he
          · rw [SimpleGraph.mem_edgeSet]
            refine ⟨hxy, hxreal, hyreal, ?_⟩
            by_cases hab : a = b
            · exact Or.inl hab
            · exact Or.inr (Or.inr ⟨hab, rfl⟩)
          · have hE1 := hE.1 e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
            induction e using Sym2.ind with
            | h p q =>
              rw [SimpleGraph.mem_edgeSet] at hE1 ⊢
              have hp := hE'av _ he p (by simp)
              have hq := hE'av _ he q (by simp)
              exact old_edge hE1 ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩
        · intro e he e' he' hne z hz hz'
          rcases Finset.mem_insert.1 he with rfl | he <;>
            rcases Finset.mem_insert.1 he' with rfl | he'
          · exact hne rfl
          · have : z = x ∨ z = y := by simpa [f] using hz
            rcases this with rfl | rfl
            · exact (hE'av _ he' z hz').2.2.1 rfl
            · exact (hE'av _ he' z hz').2.2.2 rfl
          · have : z = x ∨ z = y := by simpa [f] using hz'
            rcases this with rfl | rfl
            · exact (hE'av _ he z hz).2.2.1 rfl
            · exact (hE'av _ he z hz).2.2.2 rfl
          · exact hdisj e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
              e' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he')) hne z hz hz'
      have hP := ih (G2 G v a b) (insert v A) hA1 E2 hM2 (by omega)
      refine packing_transfer (H := G2 G v a b) (v := v) (a := a) (b := b) ?_ ?_ hP
      · rintro p q (⟨h, _, _⟩ | ⟨_, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h, hGa, hGb⟩
      · rintro w (⟨_, h, _⟩ | ⟨hne, h⟩)
        · exact h rfl
        · rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hpx h1.symm
          · exact hpy h1.symm
    · push Not at hcase
      set E1 := E.filter (fun e => Sum.inl v ∉ e ∧ Sum.inr v ∉ e)
      have hcard : E.card ≤ E1.card + 1 := by
        have hle : (E.filter (fun e => ¬ (Sum.inl v ∉ e ∧ Sum.inr v ∉ e))).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro e he e' he'
          simp only [Finset.mem_filter, not_and_or, not_not] at he he'
          by_contra hne
          have hd := hE.2 e he.1 e' he'.1 hne
          rcases he.2 with h1 | h1 <;> rcases he'.2 with h2 | h2
          · exact hd _ h1 h2
          · obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 h1
            obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 h2
            have := hcase x y he.1 he'.1
            subst this
            exact hd (Sum.inr v) (by simp) (by simp)
          · obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 h2
            obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 h1
            have := hcase x y he'.1 he.1
            subst this
            exact hd (Sum.inr v) (by simp) (by simp)
          · exact hd _ h1 h2
        have := Finset.card_filter_add_card_filter_not
          (s := E) (fun e => Sum.inl v ∉ e ∧ Sum.inr v ∉ e)
        change E1.card + _ = _ at this
        omega
      have hM1 : MSet (G2 G v v v) (insert v A) E1 := by
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [E1, Finset.mem_filter] at he
          have hE1 := hE.1 e he.1
          induction e using Sym2.ind with
          | h p q =>
            rw [SimpleGraph.mem_edgeSet] at hE1 ⊢
            obtain ⟨_, h1, h2⟩ := he
            simp only [Sym2.mem_iff, not_or] at h1 h2
            exact old_edge hE1 ⟨fun h => h1.1 h.symm, fun h => h2.1 h.symm⟩
              ⟨fun h => h1.2 h.symm, fun h => h2.2 h.symm⟩
        · intro e he e' he' hne z hz hz'
          simp only [E1, Finset.mem_filter] at he he'
          exact hE.2 e he.1 e' he'.1 hne z hz hz'
      have hP := ih (G2 G v v v) (insert v A) hA1 E1 hM1 (by omega)
      refine packing_transfer (H := G2 G v v v) (v := v) (a := v) (b := v) ?_ ?_ hP
      · rintro p q (⟨h, _, _⟩ | ⟨hne, h⟩)
        · exact Or.inl h
        · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.trans h2.symm) hne
      · rintro w (⟨_, h, _⟩ | ⟨hne, h⟩)
        · exact h rfl
        · rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact hne h2.symm


lemma path_ne {G : SimpleGraph (Fin n)} {u v : Fin n} (w : G.Walk u v) (hp : w.IsPath)
    (hl : 1 ≤ w.length) : u ≠ v := by
  intro h
  have hnd := hp.support_nodup
  rw [← SimpleGraph.Walk.cons_tail_support] at hnd
  have hnil : ¬ w.Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff]; omega
  have hv := SimpleGraph.Walk.end_mem_tail_support hnil
  exact (List.nodup_cons.1 hnd).1 (h ▸ hv)

end GalAux

open GalAux

theorem solution {n : ℕ} (G : SimpleGraph (Fin n))
    (A : Finset (Fin n)) (k : ℕ) :
    HasTerminalPacking G A k ∨
      ∃ Z : Finset (Fin n), (Z.card : ℤ) ≤ 2 * (k : ℤ) - 2 ∧
        ∀ P : Path G, P.vertices ⊆ Finset.univ \ Z → ¬ TerminalPath A P := by
  classical
  by_cases hP : HasTerminalPacking G A k
  · exact Or.inl hP
  right
  set Gs := star G A with hGs
  obtain ⟨M, U, hM, hTB⟩ := BergeMatching.exists_tutte_berge Gs
  -- (C2) matching bound via extraction
  have hMcard : M.edgeSet.ncard + 1 ≤ (Finset.univ \ A).card + k := by
    by_contra hcon
    apply hP
    have hfin : M.edgeSet.Finite := Set.toFinite _
    refine extract k _ G A rfl hfin.toFinset ⟨?_, ?_⟩ ?_
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      exact M.edgeSet_subset he
    · intro e he e' he' hne x hx hx'
      rw [Set.Finite.mem_toFinset] at he he'
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
      obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hx'
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he he'
      have := (hM (M.edge_vert he)).unique he he'
      exact hne (by rw [this])
    · rw [← Set.ncard_eq_toFinset_card _ hfin]; omega
  -- notation
  set S := (⊤ : Gs.Subgraph).deleteVerts U
  have hmemS : ∀ x, x ∈ S.verts ↔ x ∉ U := by
    intro x; simp [S, SimpleGraph.Subgraph.deleteVerts_verts]
  let mk : (x : Fin n ⊕ Fin n) → x ∉ U → S.coe.ConnectedComponent :=
    fun x hx => S.coe.connectedComponentMk ⟨x, (hmemS x).2 hx⟩
  have mk_adj : ∀ x y (hx : x ∉ U) (hy : y ∉ U), Gs.Adj x y → mk x hx = mk y hy := by
    intro x y hx hy h
    apply SimpleGraph.ConnectedComponent.eq.2
    apply SimpleGraph.Adj.reachable
    change S.Adj x y
    rw [SimpleGraph.Subgraph.deleteVerts_adj]
    exact ⟨by simp, hx, by simp, hy, h⟩
  have mk_congr : ∀ x y (hx : x ∉ U) (hy : y ∉ U), x = y → mk x hx = mk y hy := by
    rintro x _ _ _ rfl; rfl
  -- the sets
  set Z := Finset.univ.filter (fun v : Fin n => Sum.inl v ∈ U ∧ (v ∈ A ∨ Sum.inr v ∈ U)) with hZ
  set Hf := Finset.univ.filter (fun v : Fin n => v ∉ A ∧
    ((Sum.inl v ∈ U ∧ Sum.inr v ∉ U) ∨ (Sum.inl v ∉ U ∧ Sum.inr v ∈ U))) with hHf
  set Ao := A.filter (fun a => Sum.inr a ∉ U) with hAo
  set reps := A.filter (fun a => ∃ h : Sum.inl a ∉ U, ∀ a', ∀ h' : Sum.inl a' ∉ U, a' ∈ A →
    mk (Sum.inl a') h' = mk (Sum.inl a) h → a ≤ a') with hreps
  set Ri := A.filter (fun a => Sum.inl a ∉ U ∧ a ∉ reps) with hRi
  let sc : Fin n → Fin n ⊕ Fin n := fun v => if Sum.inl v ∈ U then Sum.inr v else Sum.inl v
  have hsc : ∀ v, v ∉ Z → sc v ∉ U ∧ IsReal A (sc v) ∧ proj (sc v) = v := by
    intro v hv
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_or] at hv
    by_cases h : Sum.inl v ∈ U
    · have e : sc v = Sum.inr v := by simp [sc, h]
      rw [e]; exact ⟨(hv h).2, (hv h).1, rfl⟩
    · have e : sc v = Sum.inl v := by simp [sc, h]
      rw [e]; exact ⟨h, trivial, rfl⟩
  ----------------------------------------------------------------
  -- (C3) odd components
  have hodd : BergeMatching.oddCount Gs U ≤ reps.card + Hf.card + Ao.card := by
    set T : Finset (Fin n ⊕ Fin n) :=
      reps.image Sum.inl ∪ Hf.image sc ∪ Ao.image Sum.inr with hT
    have hTU : ∀ x ∈ T, x ∉ U := by
      intro x hx
      simp only [T, Finset.mem_union, Finset.mem_image] at hx
      rcases hx with (⟨a, ha, rfl⟩ | ⟨v, hv, rfl⟩) | ⟨a, ha, rfl⟩
      · simp only [reps, Finset.mem_filter] at ha; exact ha.2.1
      · apply (hsc v _).1
        simp only [Hf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · simp only [Ao, Finset.mem_filter] at ha; exact ha.2
    have hclaim : ∀ c ∈ S.coe.oddComponents, ∃ x ∈ T, ∃ hx : x ∉ U, mk x hx = c := by
      intro c hc
      by_cases ha : ∃ a ∈ A, ∃ h : Sum.inl a ∉ U, mk (Sum.inl a) h = c
      · set Sa := A.filter (fun a => ∃ h : Sum.inl a ∉ U, mk (Sum.inl a) h = c)
        have hne : Sa.Nonempty := by
          obtain ⟨a, haA, h, hmk⟩ := ha
          exact ⟨a, Finset.mem_filter.2 ⟨haA, h, hmk⟩⟩
        have hmin := Sa.min'_mem hne
        obtain ⟨hminA, h0, hmk0⟩ := Finset.mem_filter.1 hmin
        refine ⟨Sum.inl (Sa.min' hne), ?_, h0, hmk0⟩
        simp only [T, Finset.mem_union, Finset.mem_image]
        refine Or.inl (Or.inl ⟨_, ?_, rfl⟩)
        simp only [reps, Finset.mem_filter]
        refine ⟨hminA, h0, fun a' h' ha' heq => ?_⟩
        apply Sa.min'_le
        exact Finset.mem_filter.2 ⟨ha', h', heq.trans hmk0⟩
      by_cases hb : ∃ v ∈ Hf, ∃ h : sc v ∉ U, mk (sc v) h = c
      · obtain ⟨v, hv, h, hmk⟩ := hb
        refine ⟨sc v, ?_, h, hmk⟩
        simp only [T, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨v, hv, rfl⟩)
      by_cases hcc : ∃ a ∈ A, ∃ h : Sum.inr a ∉ U, mk (Sum.inr a) h = c
      · obtain ⟨a, haA, h, hmk⟩ := hcc
        refine ⟨Sum.inr a, ?_, h, hmk⟩
        simp only [T, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨a, Finset.mem_filter.2 ⟨haA, h⟩, rfl⟩
      exfalso
      push Not at ha hb hcc
      set C := Finset.univ.filter (fun v : Fin n => ∃ h : Sum.inl v ∉ U, mk (Sum.inl v) h = c)
      have hCmem : ∀ v, v ∈ C ↔ ∃ h : Sum.inl v ∉ U, mk (Sum.inl v) h = c := by
        intro v; simp [C]
      have hsupp : Subtype.val '' c.supp =
          ((C.image Sum.inl ∪ C.image Sum.inr : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)) := by
        ext x
        rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro ⟨⟨y, hyS⟩, hy, rfl⟩
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hy
          have hyU : y ∉ U := (hmemS _).1 hyS
          have hyc : mk y hyU = c := hy
          cases y with
          | inl v => exact Or.inl ⟨v, (hCmem v).2 ⟨hyU, hyc⟩, rfl⟩
          | inr v =>
            have hvA : v ∉ A := fun hvA => hcc v hvA hyU hyc
            have hlU : Sum.inl v ∉ U := by
              intro hl
              have hvH : v ∈ Hf := by
                simp only [Hf, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hvA, Or.inl ⟨hl, hyU⟩⟩
              have hscv : sc v = Sum.inr v := by simp [sc, hl]
              have h' : sc v ∉ U := by rw [hscv]; exact hyU
              exact hb v hvH h' ((mk_congr _ _ h' hyU hscv).trans hyc)
            refine Or.inr ⟨v, (hCmem v).2 ⟨hlU, ?_⟩, rfl⟩
            rw [← hyc]
            exact mk_adj _ _ hlU hyU ⟨by simp, trivial, hvA, Or.inl rfl⟩
        · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
          · obtain ⟨h, hmk⟩ := (hCmem v).1 hv
            exact ⟨⟨Sum.inl v, (hmemS _).2 h⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 hmk, rfl⟩
          · obtain ⟨h, hmk⟩ := (hCmem v).1 hv
            have hvA : v ∉ A := fun hvA => ha v hvA h hmk
            have hrU : Sum.inr v ∉ U := by
              intro hr
              have hvH : v ∈ Hf := by
                simp only [Hf, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hvA, Or.inr ⟨h, hr⟩⟩
              have hscv : sc v = Sum.inl v := by simp [sc, h]
              have h' : sc v ∉ U := by rw [hscv]; exact h
              exact hb v hvH h' ((mk_congr _ _ h' h hscv).trans hmk)
            refine ⟨⟨Sum.inr v, (hmemS _).2 hrU⟩, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 ?_, rfl⟩
            change mk (Sum.inr v) hrU = c
            rw [← hmk]
            exact mk_adj _ _ hrU h ⟨by simp, hvA, trivial, Or.inl rfl⟩
      have hcard : c.supp.ncard = 2 * C.card := by
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hsupp, Set.ncard_coe_finset,
          Finset.card_union_of_disjoint, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
        · ring
        · rw [Finset.disjoint_left]
          intro x hx hx'
          simp only [Finset.mem_image] at hx hx'
          obtain ⟨_, _, rfl⟩ := hx
          obtain ⟨_, _, h⟩ := hx'
          simp at h
      have : Odd c.supp.ncard := hc
      rw [hcard] at this
      exact (Nat.not_even_iff_odd.2 this) (even_two_mul _)
    -- counting
    set T' : Finset S.verts := T.subtype (fun x => x ∈ S.verts)
    have hsub : S.coe.oddComponents ⊆ ↑(T'.image S.coe.connectedComponentMk) := by
      intro c hc
      obtain ⟨x, hxT, hx, hmk⟩ := hclaim c hc
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨⟨x, (hmemS x).2 hx⟩, by simp [T', hxT], hmk⟩
    have h1 : BergeMatching.oddCount Gs U ≤ T.card := by
      unfold BergeMatching.oddCount
      calc S.coe.oddComponents.ncard ≤ (↑(T'.image S.coe.connectedComponentMk) : Set _).ncard :=
            Set.ncard_le_ncard hsub (Finset.finite_toSet _)
        _ = (T'.image S.coe.connectedComponentMk).card := Set.ncard_coe_finset _
        _ ≤ T'.card := Finset.card_image_le
        _ ≤ T.card := by
            rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
    have h2 : T.card ≤ reps.card + Hf.card + Ao.card := by
      calc T.card ≤ (reps.image Sum.inl ∪ Hf.image sc).card + (Ao.image Sum.inr).card :=
            Finset.card_union_le _ _
        _ ≤ (reps.image Sum.inl).card + (Hf.image sc).card + (Ao.image Sum.inr).card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ reps.card + Hf.card + Ao.card := by
            gcongr <;> exact Finset.card_image_le
    omega
  ----------------------------------------------------------------
  -- (C4) size of U
  have hUcard : Z.card + Hf.card + (A.card - Ao.card) ≤ U.ncard := by
    have hAo : (A.filter (fun a => Sum.inr a ∈ U)).card + Ao.card = A.card := by
      rw [hAo]; exact Finset.card_filter_add_card_filter_not _
    have e1 : U.ncard = ∑ x : Fin n ⊕ Fin n, if x ∈ U then 1 else 0 := by
      rw [← Finset.card_filter]
      rw [← Set.ncard_coe_finset]
      congr 1; ext x; simp
    have e2 : (A.filter (fun a => Sum.inr a ∈ U)).card =
        (Finset.univ.filter (fun v => v ∈ A ∧ Sum.inr v ∈ U)).card := by
      congr 1; ext v; simp
    rw [e1, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have : Z.card + Hf.card + (A.filter (fun a => Sum.inr a ∈ U)).card ≤
        ∑ v : Fin n, ((if Sum.inl v ∈ U then 1 else 0) + (if Sum.inr v ∈ U then 1 else 0)) := by
      rw [e2, hZ, hHf, Finset.card_filter, Finset.card_filter, Finset.card_filter,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro v _
      by_cases h1 : Sum.inl v ∈ U <;> by_cases h2 : Sum.inr v ∈ U <;> by_cases h3 : v ∈ A <;>
        simp [h1, h2, h3]
    omega
  ----------------------------------------------------------------
  -- (C5) the hitting set
  refine ⟨Z ∪ Ri, ?_, ?_⟩
  · have hRi : Ri.card + reps.card ≤ A.card := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro a ha
        rcases Finset.mem_union.1 ha with h | h
        · exact (Finset.mem_filter.1 h).1
        · exact (Finset.mem_filter.1 h).1
      · rw [Finset.disjoint_left]
        intro a h1 h2
        exact (Finset.mem_filter.1 h1).2.2 h2
    have hZR := Finset.card_union_le Z Ri
    have hAo : Ao.card ≤ A.card := Finset.card_filter_le _ _
    have hnat : Nat.card (Fin n ⊕ Fin n) = n + n := by simp
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    rw [hnat] at hTB
    have : (Z ∪ Ri).card + 2 ≤ 2 * k := by omega
    omega
  · intro P hPZ hT
    obtain ⟨hl, ha, ha'⟩ := hT
    have hnotZ : ∀ x ∈ P.walk.support, x ∉ Z := by
      intro x hx hxZ
      have := hPZ (show x ∈ P.vertices by simp [Path.vertices, hx])
      simp [hxZ] at this
    have hnotRi : ∀ x ∈ P.walk.support, x ∉ Ri := by
      intro x hx hxR
      have := hPZ (show x ∈ P.vertices by simp [Path.vertices, hx])
      simp [hxR] at this
    have hreach : ∀ {u v : Fin n} (w : G.Walk u v), (∀ x ∈ w.support, x ∉ Z) →
        ∀ hu hv, mk (sc u) hu = mk (sc v) hv := by
      intro u v w
      induction w with
      | nil => intro _ _ _; rfl
      | @cons u r v h w ih =>
        intro hw hu hv
        have hr : r ∉ Z := hw r (by simp)
        have hu' : u ∉ Z := hw u (by simp)
        rw [← ih (fun x hx => hw x (by simp [hx])) (hsc r hr).1 hv]
        refine mk_adj _ _ hu (hsc r hr).1 ?_
        obtain ⟨_, hur, hup⟩ := hsc u hu'
        obtain ⟨_, hrr, hrp⟩ := hsc r hr
        refine ⟨fun he => h.ne (by rw [← hup, ← hrp, he]), hur, hrr, Or.inr ?_⟩
        rw [hup, hrp]; exact h
    have hfZ := hnotZ _ P.walk.start_mem_support
    have hlZ := hnotZ _ P.walk.end_mem_support
    have hm := hreach P.walk hnotZ (hsc _ hfZ).1 (hsc _ hlZ).1
    have hfU : Sum.inl P.first ∉ U := by
      intro h; apply hfZ; simp [Z, h, ha]
    have hlU : Sum.inl P.last ∉ U := by
      intro h; apply hlZ; simp [Z, h, ha']
    have hscf : sc P.first = Sum.inl P.first := by simp [sc, hfU]
    have hscl : sc P.last = Sum.inl P.last := by simp [sc, hlU]
    have hmm : mk (Sum.inl P.first) hfU = mk (Sum.inl P.last) hlU := by
      have e1 : mk (sc P.first) (hsc _ hfZ).1 = mk (Sum.inl P.first) hfU := by
        simp only [mk]; congr 2
      have e2 : mk (sc P.last) (hsc _ hlZ).1 = mk (Sum.inl P.last) hlU := by
        simp only [mk]; congr 2
      rw [← e1, ← e2, hm]
    have hfr : P.first ∈ reps := by
      by_contra h
      exact hnotRi _ P.walk.start_mem_support (Finset.mem_filter.2 ⟨ha, hfU, h⟩)
    have hlr : P.last ∈ reps := by
      by_contra h
      exact hnotRi _ P.walk.end_mem_support (Finset.mem_filter.2 ⟨ha', hlU, h⟩)
    obtain ⟨_, hf0, hfmin⟩ := Finset.mem_filter.1 hfr
    obtain ⟨_, hl0, hlmin⟩ := Finset.mem_filter.1 hlr
    have h1 := hfmin P.last hlU ha' hmm.symm
    have h2 := hlmin P.first hfU ha hmm
    exact path_ne P.walk P.isPath hl (le_antisymm h1 h2)
