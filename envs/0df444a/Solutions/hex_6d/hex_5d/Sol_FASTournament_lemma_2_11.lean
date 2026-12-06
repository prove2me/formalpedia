-- Prove2me | solution 1 for FASTournament.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:07:34.511304+00:00
-- url     : https://prove2.me/submissions/8745c364-39ca-41d6-869e-4f83f08b90bb

import Mathlib
import Definitions.hex_65.hex_e8.Def_FASTournament_InQ
import Definitions.hex_83.hex_11.Def_FASTournament_MobiusFree

namespace FASTournament

namespace L211Proof

variable {V : Type*}

theorem arc_mono (G : Digraph V) (hT : IsTournament G) (blk : V → ℕ)
    (hfwd : ∀ x y, 1 ≤ blk x → blk x < blk y → G.Adj x y) (x y : V) (hxy : G.Adj x y)
    (_hx : 1 ≤ blk x) (hy : 1 ≤ blk y) : blk x ≤ blk y := by
  by_contra h
  have hyx := hfwd y x hy (by omega)
  have hne : x ≠ y := by
    rintro rfl
    exact hT.1 x hxy
  exact ((hT.2 x y hne).mp hxy) hyx

theorem no_four (G : Digraph V) (blk : V → ℕ) (k : ℕ) (hle : ∀ x, blk x ≤ k)
    (hblk : ∀ j, 1 ≤ j → j ≤ k → IsSingletonOrTriangle G {x | blk x = j})
    (a b c d : V) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (h1 : 1 ≤ blk a) (e1 : blk b = blk a) (e2 : blk c = blk a)
    (e3 : blk d = blk a) : False := by
  have ha : a ∈ {x | blk x = blk a} := rfl
  have hb : b ∈ {x | blk x = blk a} := e1
  have hc : c ∈ {x | blk x = blk a} := e2
  have hd : d ∈ {x | blk x = blk a} := e3
  rcases hblk (blk a) h1 (hle a) with ⟨p, hp⟩ | ⟨p, q, r, -, -, -, hU, -⟩
  · rw [hp] at ha hb
    exact hab (ha.trans hb.symm)
  · rw [hU] at ha hb hc hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all

theorem not_K33 (G : Digraph V) (hG : InQ G) : ¬ ContainsSubgraph K33 G := by
  rintro ⟨f, hf⟩
  obtain ⟨hT, c, k, blk, h0, hle, hblk, hfwd⟩ := hG
  have A : ∀ a b : Fin 6, K33.Adj a b → 1 ≤ blk (f a) → 1 ≤ blk (f b) → blk (f a) ≤ blk (f b) :=
    fun a b h => arc_mono G hT blk hfwd _ _ (hf a b h)
  have Z : ∀ i j : Fin 6, blk (f i) = 0 → blk (f j) = 0 → i = j := fun i j hi hj =>
    f.injective (((h0 _).mp hi).trans ((h0 _).mp hj).symm)
  have N : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 ≤ blk (f a) → blk (f b) = blk (f a) → blk (f c) = blk (f a) → blk (f d) = blk (f a) → False :=
    fun a b c d hab hac had hbc hbd hcd => no_four G blk k hle hblk _ _ _ _ (f.injective.ne hab)
      (f.injective.ne hac) (f.injective.ne had) (f.injective.ne hbc) (f.injective.ne hbd) (f.injective.ne hcd)
  by_cases z0 : blk (f 0) = 0
  · have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 0 1 z0 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 0 2 z0 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 0 3 z0 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 0 4 z0 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 0 5 z0 h) (by decide)
    have := A 2 3 (by unfold K33; decide) (by omega) (by omega)
    have := A 3 4 (by unfold K33; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33; decide) (by omega) (by omega)
    have := A 5 2 (by unfold K33; decide) (by omega) (by omega)
    exact N 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z1 : blk (f 1) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 1 0 z1 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 1 2 z1 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 1 3 z1 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 1 4 z1 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 1 5 z1 h) (by decide)
    have := A 2 3 (by unfold K33; decide) (by omega) (by omega)
    have := A 3 4 (by unfold K33; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33; decide) (by omega) (by omega)
    have := A 5 2 (by unfold K33; decide) (by omega) (by omega)
    exact N 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z2 : blk (f 2) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 2 0 z2 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 2 1 z2 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 2 3 z2 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 2 4 z2 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 2 5 z2 h) (by decide)
    have := A 0 1 (by unfold K33; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33; decide) (by omega) (by omega)
    have := A 5 0 (by unfold K33; decide) (by omega) (by omega)
    have := A 1 4 (by unfold K33; decide) (by omega) (by omega)
    exact N 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z3 : blk (f 3) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 3 0 z3 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 3 1 z3 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 3 2 z3 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 3 4 z3 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 3 5 z3 h) (by decide)
    have := A 0 1 (by unfold K33; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33; decide) (by omega) (by omega)
    have := A 5 0 (by unfold K33; decide) (by omega) (by omega)
    have := A 1 4 (by unfold K33; decide) (by omega) (by omega)
    exact N 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z4 : blk (f 4) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 4 0 z4 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 4 1 z4 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 4 2 z4 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 4 3 z4 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 4 5 z4 h) (by decide)
    have := A 0 1 (by unfold K33; decide) (by omega) (by omega)
    have := A 1 2 (by unfold K33; decide) (by omega) (by omega)
    have := A 2 3 (by unfold K33; decide) (by omega) (by omega)
    have := A 3 0 (by unfold K33; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z5 : blk (f 5) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 5 0 z5 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 5 1 z5 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 5 2 z5 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 5 3 z5 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 5 4 z5 h) (by decide)
    have := A 0 1 (by unfold K33; decide) (by omega) (by omega)
    have := A 1 2 (by unfold K33; decide) (by omega) (by omega)
    have := A 2 3 (by unfold K33; decide) (by omega) (by omega)
    have := A 3 0 (by unfold K33; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  have := A 0 1 (by unfold K33; decide) (by omega) (by omega)
  have := A 1 2 (by unfold K33; decide) (by omega) (by omega)
  have := A 2 3 (by unfold K33; decide) (by omega) (by omega)
  have := A 3 0 (by unfold K33; decide) (by omega) (by omega)
  have := A 3 4 (by unfold K33; decide) (by omega) (by omega)
  have := A 4 5 (by unfold K33; decide) (by omega) (by omega)
  have := A 5 2 (by unfold K33; decide) (by omega) (by omega)
  have := A 5 0 (by unfold K33; decide) (by omega) (by omega)
  have := A 1 4 (by unfold K33; decide) (by omega) (by omega)
  exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)

theorem not_K33prime (G : Digraph V) (hG : InQ G) : ¬ ContainsSubgraph K33prime G := by
  rintro ⟨f, hf⟩
  obtain ⟨hT, c, k, blk, h0, hle, hblk, hfwd⟩ := hG
  have A : ∀ a b : Fin 7, K33prime.Adj a b → 1 ≤ blk (f a) → 1 ≤ blk (f b) → blk (f a) ≤ blk (f b) :=
    fun a b h => arc_mono G hT blk hfwd _ _ (hf a b h)
  have Z : ∀ i j : Fin 7, blk (f i) = 0 → blk (f j) = 0 → i = j := fun i j hi hj =>
    f.injective (((h0 _).mp hi).trans ((h0 _).mp hj).symm)
  have N : ∀ a b c d : Fin 7, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 ≤ blk (f a) → blk (f b) = blk (f a) → blk (f c) = blk (f a) → blk (f d) = blk (f a) → False :=
    fun a b c d hab hac had hbc hbd hcd => no_four G blk k hle hblk _ _ _ _ (f.injective.ne hab)
      (f.injective.ne hac) (f.injective.ne had) (f.injective.ne hbc) (f.injective.ne hbd) (f.injective.ne hcd)
  by_cases z0 : blk (f 0) = 0
  · have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 0 1 z0 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 0 2 z0 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 0 3 z0 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 0 4 z0 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 0 5 z0 h) (by decide)
    have n6 : blk (f 6) ≠ 0 := fun h => absurd (Z 0 6 z0 h) (by decide)
    have := A 2 3 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 3 4 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 5 6 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 6 2 (by unfold K33prime; decide) (by omega) (by omega)
    exact N 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z1 : blk (f 1) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 1 0 z1 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 1 2 z1 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 1 3 z1 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 1 4 z1 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 1 5 z1 h) (by decide)
    have n6 : blk (f 6) ≠ 0 := fun h => absurd (Z 1 6 z1 h) (by decide)
    have := A 2 3 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 3 4 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 5 6 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 6 2 (by unfold K33prime; decide) (by omega) (by omega)
    exact N 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z2 : blk (f 2) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 2 0 z2 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 2 1 z2 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 2 3 z2 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 2 4 z2 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 2 5 z2 h) (by decide)
    have n6 : blk (f 6) ≠ 0 := fun h => absurd (Z 2 6 z2 h) (by decide)
    have := A 0 1 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 5 0 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 1 4 (by unfold K33prime; decide) (by omega) (by omega)
    exact N 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z3 : blk (f 3) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 3 0 z3 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 3 1 z3 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 3 2 z3 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 3 4 z3 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 3 5 z3 h) (by decide)
    have n6 : blk (f 6) ≠ 0 := fun h => absurd (Z 3 6 z3 h) (by decide)
    have := A 0 1 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 5 0 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 1 4 (by unfold K33prime; decide) (by omega) (by omega)
    exact N 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z4 : blk (f 4) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 4 0 z4 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 4 1 z4 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 4 2 z4 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 4 3 z4 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 4 5 z4 h) (by decide)
    have n6 : blk (f 6) ≠ 0 := fun h => absurd (Z 4 6 z4 h) (by decide)
    have := A 0 1 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 1 2 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 2 3 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 3 0 (by unfold K33prime; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z5 : blk (f 5) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 5 0 z5 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 5 1 z5 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 5 2 z5 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 5 3 z5 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 5 4 z5 h) (by decide)
    have n6 : blk (f 6) ≠ 0 := fun h => absurd (Z 5 6 z5 h) (by decide)
    have := A 0 1 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 1 2 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 2 3 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 3 0 (by unfold K33prime; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z6 : blk (f 6) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 6 0 z6 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 6 1 z6 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 6 2 z6 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 6 3 z6 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 6 4 z6 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 6 5 z6 h) (by decide)
    have := A 0 1 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 1 2 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 2 3 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 3 0 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 3 4 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 4 5 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 5 0 (by unfold K33prime; decide) (by omega) (by omega)
    have := A 1 4 (by unfold K33prime; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  have := A 0 1 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 1 2 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 2 3 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 3 0 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 3 4 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 4 5 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 5 6 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 6 2 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 5 0 (by unfold K33prime; decide) (by omega) (by omega)
  have := A 1 4 (by unfold K33prime; decide) (by omega) (by omega)
  exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)

theorem not_M5 (G : Digraph V) (hG : InQ G) : ¬ ContainsSubgraph M5 G := by
  rintro ⟨f, hf⟩
  obtain ⟨hT, c, k, blk, h0, hle, hblk, hfwd⟩ := hG
  have A : ∀ a b : Fin 6, M5.Adj a b → 1 ≤ blk (f a) → 1 ≤ blk (f b) → blk (f a) ≤ blk (f b) :=
    fun a b h => arc_mono G hT blk hfwd _ _ (hf a b h)
  have Z : ∀ i j : Fin 6, blk (f i) = 0 → blk (f j) = 0 → i = j := fun i j hi hj =>
    f.injective (((h0 _).mp hi).trans ((h0 _).mp hj).symm)
  have N : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 ≤ blk (f a) → blk (f b) = blk (f a) → blk (f c) = blk (f a) → blk (f d) = blk (f a) → False :=
    fun a b c d hab hac had hbc hbd hcd => no_four G blk k hle hblk _ _ _ _ (f.injective.ne hab)
      (f.injective.ne hac) (f.injective.ne had) (f.injective.ne hbc) (f.injective.ne hbd) (f.injective.ne hcd)
  by_cases z0 : blk (f 0) = 0
  · have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 0 1 z0 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 0 2 z0 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 0 3 z0 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 0 4 z0 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 0 5 z0 h) (by decide)
    have := A 1 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 3 (by unfold M5; decide) (by omega) (by omega)
    have := A 3 1 (by unfold M5; decide) (by omega) (by omega)
    have := A 3 4 (by unfold M5; decide) (by omega) (by omega)
    have := A 4 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 5 (by unfold M5; decide) (by omega) (by omega)
    have := A 5 4 (by unfold M5; decide) (by omega) (by omega)
    have := A 1 5 (by unfold M5; decide) (by omega) (by omega)
    exact N 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z1 : blk (f 1) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 1 0 z1 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 1 2 z1 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 1 3 z1 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 1 4 z1 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 1 5 z1 h) (by decide)
    have := A 2 3 (by unfold M5; decide) (by omega) (by omega)
    have := A 3 4 (by unfold M5; decide) (by omega) (by omega)
    have := A 4 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 5 (by unfold M5; decide) (by omega) (by omega)
    have := A 5 4 (by unfold M5; decide) (by omega) (by omega)
    exact N 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z2 : blk (f 2) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 2 0 z2 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 2 1 z2 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 2 3 z2 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 2 4 z2 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 2 5 z2 h) (by decide)
    have := A 0 1 (by unfold M5; decide) (by omega) (by omega)
    have := A 5 4 (by unfold M5; decide) (by omega) (by omega)
    have := A 1 5 (by unfold M5; decide) (by omega) (by omega)
    have := A 4 0 (by unfold M5; decide) (by omega) (by omega)
    exact N 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z3 : blk (f 3) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 3 0 z3 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 3 1 z3 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 3 2 z3 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 3 4 z3 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 3 5 z3 h) (by decide)
    have := A 0 1 (by unfold M5; decide) (by omega) (by omega)
    have := A 1 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 0 (by unfold M5; decide) (by omega) (by omega)
    have := A 4 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 5 (by unfold M5; decide) (by omega) (by omega)
    have := A 5 4 (by unfold M5; decide) (by omega) (by omega)
    have := A 1 5 (by unfold M5; decide) (by omega) (by omega)
    have := A 4 0 (by unfold M5; decide) (by omega) (by omega)
    exact N 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z4 : blk (f 4) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 4 0 z4 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 4 1 z4 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 4 2 z4 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 4 3 z4 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 4 5 z4 h) (by decide)
    have := A 0 1 (by unfold M5; decide) (by omega) (by omega)
    have := A 1 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 0 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 3 (by unfold M5; decide) (by omega) (by omega)
    have := A 3 1 (by unfold M5; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z5 : blk (f 5) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 5 0 z5 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 5 1 z5 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 5 2 z5 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 5 3 z5 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 5 4 z5 h) (by decide)
    have := A 0 1 (by unfold M5; decide) (by omega) (by omega)
    have := A 1 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 0 (by unfold M5; decide) (by omega) (by omega)
    have := A 2 3 (by unfold M5; decide) (by omega) (by omega)
    have := A 3 1 (by unfold M5; decide) (by omega) (by omega)
    have := A 3 4 (by unfold M5; decide) (by omega) (by omega)
    have := A 4 2 (by unfold M5; decide) (by omega) (by omega)
    have := A 4 0 (by unfold M5; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  have := A 0 1 (by unfold M5; decide) (by omega) (by omega)
  have := A 1 2 (by unfold M5; decide) (by omega) (by omega)
  have := A 2 0 (by unfold M5; decide) (by omega) (by omega)
  have := A 2 3 (by unfold M5; decide) (by omega) (by omega)
  have := A 3 1 (by unfold M5; decide) (by omega) (by omega)
  have := A 3 4 (by unfold M5; decide) (by omega) (by omega)
  have := A 4 2 (by unfold M5; decide) (by omega) (by omega)
  have := A 2 5 (by unfold M5; decide) (by omega) (by omega)
  have := A 5 4 (by unfold M5; decide) (by omega) (by omega)
  have := A 1 5 (by unfold M5; decide) (by omega) (by omega)
  have := A 4 0 (by unfold M5; decide) (by omega) (by omega)
  exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)

theorem not_M5star (G : Digraph V) (hG : InQ G) : ¬ ContainsSubgraph M5star G := by
  rintro ⟨f, hf⟩
  obtain ⟨hT, c, k, blk, h0, hle, hblk, hfwd⟩ := hG
  have A : ∀ a b : Fin 6, M5star.Adj a b → 1 ≤ blk (f a) → 1 ≤ blk (f b) → blk (f a) ≤ blk (f b) :=
    fun a b h => arc_mono G hT blk hfwd _ _ (hf a b h)
  have Z : ∀ i j : Fin 6, blk (f i) = 0 → blk (f j) = 0 → i = j := fun i j hi hj =>
    f.injective (((h0 _).mp hi).trans ((h0 _).mp hj).symm)
  have N : ∀ a b c d : Fin 6, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      1 ≤ blk (f a) → blk (f b) = blk (f a) → blk (f c) = blk (f a) → blk (f d) = blk (f a) → False :=
    fun a b c d hab hac had hbc hbd hcd => no_four G blk k hle hblk _ _ _ _ (f.injective.ne hab)
      (f.injective.ne hac) (f.injective.ne had) (f.injective.ne hbc) (f.injective.ne hbd) (f.injective.ne hcd)
  by_cases z0 : blk (f 0) = 0
  · have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 0 1 z0 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 0 2 z0 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 0 3 z0 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 0 4 z0 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 0 5 z0 h) (by decide)
    have := A 2 1 (by unfold M5star; decide) (by omega) (by omega)
    have := A 3 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 1 3 (by unfold M5star; decide) (by omega) (by omega)
    have := A 4 3 (by unfold M5star; decide) (by omega) (by omega)
    have := A 2 4 (by unfold M5star; decide) (by omega) (by omega)
    have := A 5 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 4 5 (by unfold M5star; decide) (by omega) (by omega)
    have := A 5 1 (by unfold M5star; decide) (by omega) (by omega)
    exact N 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z1 : blk (f 1) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 1 0 z1 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 1 2 z1 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 1 3 z1 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 1 4 z1 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 1 5 z1 h) (by decide)
    have := A 3 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 4 3 (by unfold M5star; decide) (by omega) (by omega)
    have := A 2 4 (by unfold M5star; decide) (by omega) (by omega)
    have := A 5 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 4 5 (by unfold M5star; decide) (by omega) (by omega)
    exact N 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z2 : blk (f 2) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 2 0 z2 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 2 1 z2 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 2 3 z2 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 2 4 z2 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 2 5 z2 h) (by decide)
    have := A 1 0 (by unfold M5star; decide) (by omega) (by omega)
    have := A 4 5 (by unfold M5star; decide) (by omega) (by omega)
    have := A 5 1 (by unfold M5star; decide) (by omega) (by omega)
    have := A 0 4 (by unfold M5star; decide) (by omega) (by omega)
    exact N 0 1 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z3 : blk (f 3) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 3 0 z3 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 3 1 z3 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 3 2 z3 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 3 4 z3 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 3 5 z3 h) (by decide)
    have := A 1 0 (by unfold M5star; decide) (by omega) (by omega)
    have := A 2 1 (by unfold M5star; decide) (by omega) (by omega)
    have := A 0 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 2 4 (by unfold M5star; decide) (by omega) (by omega)
    have := A 5 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 4 5 (by unfold M5star; decide) (by omega) (by omega)
    have := A 5 1 (by unfold M5star; decide) (by omega) (by omega)
    have := A 0 4 (by unfold M5star; decide) (by omega) (by omega)
    exact N 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z4 : blk (f 4) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 4 0 z4 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 4 1 z4 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 4 2 z4 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 4 3 z4 h) (by decide)
    have n5 : blk (f 5) ≠ 0 := fun h => absurd (Z 4 5 z4 h) (by decide)
    have := A 1 0 (by unfold M5star; decide) (by omega) (by omega)
    have := A 2 1 (by unfold M5star; decide) (by omega) (by omega)
    have := A 0 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 3 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 1 3 (by unfold M5star; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  by_cases z5 : blk (f 5) = 0
  · have n0 : blk (f 0) ≠ 0 := fun h => absurd (Z 5 0 z5 h) (by decide)
    have n1 : blk (f 1) ≠ 0 := fun h => absurd (Z 5 1 z5 h) (by decide)
    have n2 : blk (f 2) ≠ 0 := fun h => absurd (Z 5 2 z5 h) (by decide)
    have n3 : blk (f 3) ≠ 0 := fun h => absurd (Z 5 3 z5 h) (by decide)
    have n4 : blk (f 4) ≠ 0 := fun h => absurd (Z 5 4 z5 h) (by decide)
    have := A 1 0 (by unfold M5star; decide) (by omega) (by omega)
    have := A 2 1 (by unfold M5star; decide) (by omega) (by omega)
    have := A 0 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 3 2 (by unfold M5star; decide) (by omega) (by omega)
    have := A 1 3 (by unfold M5star; decide) (by omega) (by omega)
    have := A 4 3 (by unfold M5star; decide) (by omega) (by omega)
    have := A 2 4 (by unfold M5star; decide) (by omega) (by omega)
    have := A 0 4 (by unfold M5star; decide) (by omega) (by omega)
    exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
  have := A 1 0 (by unfold M5star; decide) (by omega) (by omega)
  have := A 2 1 (by unfold M5star; decide) (by omega) (by omega)
  have := A 0 2 (by unfold M5star; decide) (by omega) (by omega)
  have := A 3 2 (by unfold M5star; decide) (by omega) (by omega)
  have := A 1 3 (by unfold M5star; decide) (by omega) (by omega)
  have := A 4 3 (by unfold M5star; decide) (by omega) (by omega)
  have := A 2 4 (by unfold M5star; decide) (by omega) (by omega)
  have := A 5 2 (by unfold M5star; decide) (by omega) (by omega)
  have := A 4 5 (by unfold M5star; decide) (by omega) (by omega)
  have := A 5 1 (by unfold M5star; decide) (by omega) (by omega)
  have := A 0 4 (by unfold M5star; decide) (by omega) (by omega)
  exact N 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)

theorem lemma_2_11 {V : Type*} [Fintype V] (G : Digraph V) (hG : InQ G) :
    MobiusFree G :=
  ⟨not_K33 G hG, not_K33prime G hG, not_M5 G hG, not_M5star G hG⟩

end L211Proof

end FASTournament

open FASTournament in
theorem solution {V : Type*} [Fintype V] (G : Digraph V) (hG : InQ G) :
    MobiusFree G :=
  L211Proof.lemma_2_11 G hG

