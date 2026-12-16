-- Prove2me | solution 1 for Prove2MeRainbowStarGirth.triangle_free_without_infinite_biclique
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T21:45:19.973652+00:00
-- url     : https://prove2.me/submissions/68d46f55-14c9-440a-a234-91ae317daeac

import Definitions.hex_f2.hex_db.Def_Prove2MeRainbowStarGirth
import Mathlib

namespace RSBSol

open Prove2MeRainbowStarGirth Finset

def V : ℕ → Type
  | 0 => Unit
  | k + 1 => Fin (k * (k + 1) + 1) ⊕ ((Fin (k + 1) ↪ Fin (k * (k + 1) + 1)) × (Fin (k + 1) → ℕ) × V k)

def part : (k : ℕ) → V k → Fin (k + 1)
  | 0, _ => 0
  | k + 1, Sum.inl _ => Fin.last (k + 1)
  | k + 1, Sum.inr (_, _, x) => (part k x).castSucc

def Adj : (k : ℕ) → V k → V k → Prop
  | 0, _, _ => False
  | _ + 1, Sum.inl _, Sum.inl _ => False
  | k + 1, Sum.inl r, Sum.inr (t, _, x) => t (part k x) = r
  | k + 1, Sum.inr (t, _, x), Sum.inl r => t (part k x) = r
  | k + 1, Sum.inr (t, iv, x), Sum.inr (t', iv', y) => t = t' ∧ iv = iv' ∧ Adj k x y

def lab : (k : ℕ) → V k → V k → ℕ
  | 0, _, _ => 0
  | _ + 1, Sum.inl _, Sum.inl _ => 0
  | k + 1, Sum.inl _, Sum.inr (_, iv, x) => iv (part k x)
  | k + 1, Sum.inr (_, iv, x), Sum.inl _ => iv (part k x)
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y) => lab k x y

theorem adj_symm : ∀ k (x y : V k), Adj k x y → Adj k y x
  | 0, _, _, h => h
  | _ + 1, Sum.inl _, Sum.inl _, h => h
  | _ + 1, Sum.inl _, Sum.inr _, h => h
  | _ + 1, Sum.inr _, Sum.inl _, h => h
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y), h => ⟨h.1.symm, h.2.1.symm, adj_symm k x y h.2.2⟩

theorem adj_irrefl : ∀ k (x : V k), ¬ Adj k x x
  | 0, _, h => h
  | _ + 1, Sum.inl _, h => h
  | k + 1, Sum.inr (_, _, x), h => adj_irrefl k x h.2.2

theorem lab_symm : ∀ k (x y : V k), lab k x y = lab k y x
  | 0, _, _ => rfl
  | _ + 1, Sum.inl _, Sum.inl _ => rfl
  | _ + 1, Sum.inl _, Sum.inr _ => rfl
  | _ + 1, Sum.inr _, Sum.inl _ => rfl
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y) => lab_symm k x y

theorem part_ne : ∀ k (x y : V k), Adj k x y → part k x ≠ part k y
  | 0, _, _, h => h.elim
  | _ + 1, Sum.inl _, Sum.inl _, h => h.elim
  | k + 1, Sum.inl _, Sum.inr (_, _, y), _ => by
      simp only [part]; exact (Fin.castSucc_lt_last _).ne'
  | k + 1, Sum.inr (_, _, x), Sum.inl _, _ => by
      simp only [part]; exact (Fin.castSucc_lt_last _).ne
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y), h => by
      simp only [part]
      intro e
      exact part_ne k x y h.2.2 (Fin.castSucc_injective _ e)

theorem no_tri : ∀ k (x y z : V k), Adj k x y → Adj k y z → Adj k z x → False
  | 0, _, _, _, h, _, _ => h
  | _ + 1, Sum.inl _, Sum.inl _, _, h, _, _ => h
  | _ + 1, _, Sum.inl _, Sum.inl _, _, h, _ => h
  | _ + 1, Sum.inl _, _, Sum.inl _, _, _, h => h
  | k + 1, Sum.inl r, Sum.inr (t, _, y), Sum.inr (t', _, z), h1, h2, h3 => by
      simp only [Adj] at h1 h2 h3
      obtain ⟨rfl, -, h2⟩ := h2
      exact part_ne k y z h2 (t.injective (h1.trans h3.symm))
  | k + 1, Sum.inr (t, _, x), Sum.inl r, Sum.inr (t', _, z), h1, h2, h3 => by
      simp only [Adj] at h1 h2 h3
      obtain ⟨rfl, -, h3⟩ := h3
      exact part_ne k z x h3 (t'.injective (h2.trans h1.symm))
  | k + 1, Sum.inr (t, _, x), Sum.inr (t', _, y), Sum.inl r, h1, h2, h3 => by
      simp only [Adj] at h1 h2 h3
      obtain ⟨rfl, -, h1⟩ := h1
      exact part_ne k x y h1 (t.injective (h3.trans h2.symm))
  | k + 1, Sum.inr (_, _, x), Sum.inr (_, _, y), Sum.inr (_, _, z), h1, h2, h3 =>
      no_tri k x y z h1.2.2 h2.2.2 h3.2.2

theorem rainbow : ∀ k {C : Type} [DecidableEq C] (c : V k → C) (A : Finset C), A.card ≤ k →
    (∀ x, c x ∈ A) → ∃ v, ∀ i, ∃ w, Adj k v w ∧ c w = c v ∧ lab k v w = i
  | 0, _, _, c, A, hA, hc => by
      have : A = ∅ := Finset.card_eq_zero.1 (by omega)
      exact absurd (hc ()) (by rw [this]; simp)
  | k + 1, C, _, c, A, hA, hc => by
      classical
      obtain ⟨a, haA, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (s := (univ : Finset (Fin (k * (k + 1) + 1)))) (t := A) (n := k)
        (f := fun r => c (Sum.inl r)) (fun r _ => hc _)
        (by rw [card_univ, Fintype.card_fin]; nlinarith)
      set F := (univ : Finset (Fin (k * (k + 1) + 1))).filter (fun r => c (Sum.inl r) = a) with hF
      have hFc : k + 1 ≤ F.card := hfib
      set g := F.orderEmbOfFin rfl
      let t : Fin (k + 1) ↪ Fin (k * (k + 1) + 1) :=
        ⟨fun j => g (Fin.castLE hFc j), fun i j h => Fin.castLE_injective hFc (g.injective h)⟩
      have ht : ∀ j, c (Sum.inl (t j)) = a := fun j => by
        have := orderEmbOfFin_mem F rfl (Fin.castLE hFc j)
        exact (mem_filter.1 this).2
      by_cases hstar : ∃ j, ∀ i, ∃ w, Adj (k + 1) (Sum.inl (t j)) w ∧ c w = c (Sum.inl (t j)) ∧
          lab (k + 1) (Sum.inl (t j)) w = i
      · obtain ⟨j, hj⟩ := hstar
        exact ⟨_, hj⟩
      push Not at hstar
      choose iv hiv using hstar
      have hne : ∀ x : V k, c (Sum.inr (t, iv, x)) ≠ a := by
        intro x hx
        have h := hiv (part k x) (Sum.inr (t, iv, x)) rfl (by rw [hx, ht])
        exact h rfl
      obtain ⟨v, hv⟩ := rainbow k (fun x => c (Sum.inr (t, iv, x))) (A.erase a)
        (by rw [card_erase_of_mem haA]; omega)
        (fun x => mem_erase.2 ⟨hne x, hc _⟩)
      refine ⟨Sum.inr (t, iv, v), fun i => ?_⟩
      obtain ⟨w, hw1, hw2, hw3⟩ := hv i
      exact ⟨Sum.inr (t, iv, w), ⟨rfl, rfl, hw1⟩, hw2, hw3⟩

theorem nobic : ∀ k (A B : Set (V k)), A.Infinite → B.Infinite → ¬ (∀ x ∈ A, ∀ y ∈ B, Adj k x y)
  | 0, A, B, hA, hB, h => by
      obtain ⟨x, hx⟩ := hA.nonempty
      obtain ⟨y, hy⟩ := hB.nonempty
      exact h x hx y hy
  | k + 1, A, B, hA, hB, h => by
      have inf1 : ∀ S : Set (V (k + 1)), S.Infinite → {p | (Sum.inr p : V (k + 1)) ∈ S}.Infinite := by
        intro S hS hfin
        apply hS
        refine ((Set.finite_range (Sum.inl : Fin (k * (k + 1) + 1) → V (k + 1))).union
          (hfin.image Sum.inr)).subset ?_
        intro x hx
        rcases x with r | p
        · exact Or.inl ⟨r, rfl⟩
        · exact Or.inr ⟨p, hx, rfl⟩
      obtain ⟨⟨t0, iv0, x0⟩, hp0⟩ := (inf1 A hA).nonempty
      obtain ⟨⟨t1, iv1, y0⟩, hq0⟩ := (inf1 B hB).nonempty
      have h00 := h _ hp0 _ hq0
      obtain ⟨rfl, rfl, -⟩ := h00
      have inf2 : ∀ S : Set (V (k + 1)), {p | (Sum.inr p : V (k + 1)) ∈ S}.Infinite →
          (∀ p, (Sum.inr p : V (k + 1)) ∈ S → p.1 = t0 ∧ p.2.1 = iv0) →
          {x | (Sum.inr (t0, iv0, x) : V (k + 1)) ∈ S}.Infinite := by
        intro S hS hsame hfin
        apply hS
        refine (hfin.image (fun x => (t0, iv0, x))).subset ?_
        rintro ⟨t, iv, x⟩ hx
        obtain ⟨rfl, rfl⟩ := hsame _ hx
        exact ⟨x, hx, rfl⟩
      have hA2 := inf2 A (inf1 A hA) (fun p hp => by
        obtain ⟨h1, h2, -⟩ := h _ hp _ hq0; exact ⟨h1, h2⟩)
      have hB2 := inf2 B (inf1 B hB) (fun p hp => by
        obtain ⟨h1, h2, -⟩ := h _ hp0 _ hp; exact ⟨h1.symm, h2.symm⟩)
      exact nobic k _ _ hA2 hB2 (fun x hx y hy => (h _ hx _ hy).2.2)

theorem cV : ∀ k, Countable (V k)
  | 0 => inferInstanceAs (Countable Unit)
  | k + 1 => by
      have := cV k
      exact inferInstanceAs (Countable (Fin _ ⊕ ((Fin (k + 1) ↪ Fin (k * (k + 1) + 1)) × (Fin (k + 1) → ℕ) × V k)))

abbrev W := Σ k, V k

def UAdj : W → W → Prop
  | ⟨k, x⟩, ⟨k', y⟩ => ∃ h : k = k', Adj k' (h ▸ x) y

def ULab : W → W → ℕ
  | ⟨k, x⟩, ⟨k', y⟩ => if h : k = k' then lab k' (h ▸ x) y else 0

theorem ulab_symm (p q : W) : ULab p q = ULab q p := by
  obtain ⟨k, x⟩ := p
  obtain ⟨k', y⟩ := q
  by_cases h : k = k'
  · subst h; simp [ULab, lab_symm]
  · simp [ULab, h, Ne.symm h]

def UG : SimpleGraph W where
  Adj := UAdj
  symm := ⟨by
    rintro ⟨k, x⟩ ⟨k', y⟩ ⟨h, hh⟩
    subst h
    exact ⟨rfl, adj_symm _ _ _ hh⟩⟩
  loopless := ⟨by
    rintro ⟨k, x⟩ ⟨h, hh⟩
    exact adj_irrefl k x hh⟩

end RSBSol

open RSBSol in
theorem solution :
    ∃ (G : SimpleGraph ℕ) (label : Sym2 ℕ → ℕ),
      Prove2MeRainbowStarGirth.NoCycle G 3 ∧
      (∀ k : ℕ, Prove2MeRainbowStarGirth.RainbowStar (C := Fin k) G label) ∧
      ¬ ∃ (a b : ℕ ↪ ℕ), ∀ i j, G.Adj (a i) (b j) := by
  classical
  have : ∀ k, Countable (V k) := cV
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat W
  let fE : W ↪ ℕ := ⟨f, hf⟩
  have : Nonempty W := ⟨⟨0, ()⟩⟩
  have hinv : ∀ p, Function.invFun f (f p) = p := Function.leftInverse_invFun hf
  let label : Sym2 ℕ → ℕ :=
    Sym2.lift ⟨fun m n => ULab (Function.invFun f m) (Function.invFun f n), fun m n => ulab_symm _ _⟩
  have hmapadj : ∀ p q, (UG.map fE).Adj (f p) (f q) ↔ UAdj p q := fun p q =>
    SimpleGraph.map_adj_apply (f := fE)
  have hpre : ∀ m n, (UG.map fE).Adj m n → ∃ p q, UAdj p q ∧ f p = m ∧ f q = n := by
    intro m n h
    obtain ⟨p, q, hpq, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 h
    exact ⟨p, q, hpq, rfl, rfl⟩
  refine ⟨UG.map fE, label, ?_, ?_, ?_⟩
  · intro v p _ hlen
    -- extract a triangle from a closed walk of length 3
    obtain ⟨a, b, h1, h2, h3⟩ : ∃ a b, (UG.map fE).Adj v a ∧ (UG.map fE).Adj a b ∧ (UG.map fE).Adj b v := by
      match p, hlen with
      | .cons h1 (.cons h2 (.cons h3 .nil)), _ => exact ⟨_, _, h1, h2, h3⟩
    obtain ⟨P, Q, hPQ, rfl, rfl⟩ := hpre _ _ h1
    obtain ⟨Q', R, hQR, hQ', rfl⟩ := hpre _ _ h2
    obtain ⟨R', P', hRP, hR', hP'⟩ := hpre _ _ h3
    rw [hf hQ'] at hQR
    rw [hf hR'] at hRP
    rw [hf hP'] at hRP
    obtain ⟨k, x⟩ := P
    obtain ⟨k', y⟩ := Q
    obtain ⟨k'', z⟩ := R
    obtain ⟨rfl, hxy⟩ := hPQ
    obtain ⟨rfl, hyz⟩ := hQR
    obtain ⟨_, hzx⟩ := hRP
    exact no_tri _ x y z hxy hyz hzx
  · intro k col
    obtain ⟨v, hv⟩ := rainbow k (fun x => col (f ⟨k, x⟩)) Finset.univ (by simp) (fun _ => Finset.mem_univ _)
    refine ⟨f ⟨k, v⟩, fun i => ?_⟩
    obtain ⟨w, hw1, hw2, hw3⟩ := hv i
    refine ⟨f ⟨k, w⟩, (hmapadj _ _).2 ⟨rfl, hw1⟩, hw2, ?_⟩
    show ULab (Function.invFun f (f ⟨k, v⟩)) (Function.invFun f (f ⟨k, w⟩)) = i
    rw [hinv, hinv]
    simp [ULab, hw3]
  · rintro ⟨a, b, hab⟩
    obtain ⟨⟨k, x0⟩, ⟨k', y0⟩, h00, ha0, hb0⟩ := hpre _ _ (hab 0 0)
    obtain ⟨rfl, -⟩ := h00
    have hxs : ∀ i, ∃ x : V k, f ⟨k, x⟩ = a i := by
      intro i
      obtain ⟨⟨k₁, x⟩, Q, hPQ, hP, hQ⟩ := hpre _ _ (hab i 0)
      rw [← hb0] at hQ
      rw [hf hQ] at hPQ
      obtain ⟨rfl, -⟩ := hPQ
      exact ⟨x, hP⟩
    have hys : ∀ j, ∃ y : V k, f ⟨k, y⟩ = b j := by
      intro j
      obtain ⟨P, ⟨k₁, y⟩, hPQ, hP, hQ⟩ := hpre _ _ (hab 0 j)
      rw [← ha0] at hP
      rw [hf hP] at hPQ
      obtain ⟨rfl, -⟩ := hPQ
      exact ⟨y, hQ⟩
    choose xs hxs using hxs
    choose ys hys using hys
    have injx : Function.Injective xs := fun i j h => a.injective (by rw [← hxs, ← hxs, h])
    have injy : Function.Injective ys := fun i j h => b.injective (by rw [← hys, ← hys, h])
    apply nobic k (Set.range xs) (Set.range ys) (Set.infinite_range_of_injective injx)
      (Set.infinite_range_of_injective injy)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have := hab i j
    rw [← hxs i, ← hys j] at this
    obtain ⟨_, h⟩ := (hmapadj _ _).1 this
    exact h
