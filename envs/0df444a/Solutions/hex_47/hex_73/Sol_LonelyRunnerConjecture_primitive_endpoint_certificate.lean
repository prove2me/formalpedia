-- Prove2me | solution 1 for LonelyRunnerConjecture.primitive_endpoint_certificate
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T01:04:31.649462+00:00
-- url     : https://prove2.me/submissions/ddebcf25-19f2-4a00-b0a7-5b3c0a5dbce3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_84.hex_74.Thm_LonelyRunnerConjecture_tree_resistant_pair_sum_certificate

set_option autoImplicit false

open LonelyRunnerConjecture

/-- For a cover ordered from a root outwards, charge each point to its
first covering set. That set's parent does not cover the point. -/
private lemma tree_cover_bound {α : Type} [DecidableEq α] {k : ℕ}
    (W : Finset α) (B : Fin k → Finset α) (p : Fin k → Fin k)
    (hp : ∀ i : Fin k, 0 < i.val → p i < i)
    (hc : ∀ a ∈ W, ∃ i, a ∈ B i) :
    W.card ≤ ∑ i : Fin k, (if i.val = 0 then B i else B i \ B (p i)).card := by
  classical
  let E (i : Fin k) := if i.val = 0 then B i else B i \ B (p i)
  have hsub : W ⊆ Finset.univ.biUnion E := by
    intro a ha
    let F := Finset.univ.filter fun i => a ∈ B i
    obtain ⟨i, hi⟩ := hc a ha
    have hF : F.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let u := F.min' hF
    have hu : a ∈ B u := (Finset.mem_filter.mp (F.min'_mem hF)).2
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _, ?_⟩
    by_cases hzero : u.val = 0
    · simpa [E, hzero] using hu
    · have hpu : a ∉ B (p u) := by
        intro hap
        have hmem : p u ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hap⟩
        exact (not_lt_of_ge (F.min'_le _ hmem)) (hp u (Nat.pos_of_ne_zero hzero))
      simpa [E, hzero] using (Finset.mem_sdiff.mpr ⟨hu, hpu⟩ : a ∈ B u \ B (p u))
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le (s := Finset.univ) (t := E))

/-- Put an arbitrary rational witness on the left endpoint of one safe strip.
The maximum is taken in Q. The certificate itself uses only natural residues. -/
private lemma endpoint_of_grid {k D b : ℕ} (hk : 0 < k) (v : Fin k → ℕ)
    (hv : ∀ i, 0 < v i) (hb : b < D)
    (hgood : ∀ i, D ≤ (k + 1) * ((b * v i) % D) ∧
      (k + 1) * ((b * v i) % D) ≤ k * D) :
    ∃ j : Fin k, ∃ a : Fin (v j), ∀ i : Fin k,
      let r := (((k + 1) * a.val + 1) * v i) % ((k + 1) * v j)
      v j ≤ r ∧ r ≤ k * v j := by
  let A (i : Fin k) := b * v i / D
  let L (i : Fin k) : ℚ := ((((k + 1) * A i + 1 : ℕ) : ℚ) / (v i : ℚ))
  have hD : 0 < D := Nat.zero_lt_of_lt hb
  have hAi (i : Fin k) : A i < v i := by
    apply (Nat.div_lt_iff_lt_mul hD).2
    simpa only [Nat.mul_comm (v i) D] using Nat.mul_lt_mul_of_pos_right hb (hv i)
  have hbnds (i : Fin k) : ((k + 1) * A i + 1) * D ≤ (k + 1) * (b * v i) ∧
      (k + 1) * (b * v i) ≤ ((k + 1) * A i + k) * D := by
    have hdecomp : (b * v i) % D + D * A i = b * v i := Nat.mod_add_div _ _
    have hm := congrArg (fun z : ℕ => (k + 1) * z) hdecomp
    constructor <;> nlinarith only [hm, (hgood i).1, (hgood i).2]
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ L hne
  refine ⟨j, ⟨A j, hAi j⟩, ?_⟩
  intro i
  have hlo : ((k + 1) * A i + 1) * v j ≤ ((k + 1) * A j + 1) * v i := by
    have hvi : (0 : ℚ) < v i := by exact_mod_cast hv i
    have hvj : (0 : ℚ) < v j := by exact_mod_cast hv j
    have hcross := (div_le_div_iff₀ hvi hvj).1 (hj i (Finset.mem_univ i))
    exact_mod_cast hcross
  have hhi : ((k + 1) * A j + 1) * v i ≤ ((k + 1) * A i + k) * v j := by
    apply Nat.le_of_mul_le_mul_right (c := D) _ hD
    nlinarith only [Nat.mul_le_mul_right (v i) (hbnds j).1,
      Nat.mul_le_mul_right (v j) (hbnds i).2]
  let N := (k + 1) * v j
  let X := ((k + 1) * A j + 1) * v i
  have hlow : A i * N + v j ≤ X := by dsimp only [X, N]; nlinarith only [hlo]
  have hhigh : X ≤ A i * N + k * v j := by dsimp only [X, N]; nlinarith only [hhi]
  have hquot : X / N = A i := by
    apply Nat.div_eq_of_lt_le (by omega)
    dsimp only [N, X]
    nlinarith only [hhi, hv j]
  have hrem : X % N + N * A i = X := by
    simpa only [hquot] using (Nat.mod_add_div X N)
  rw [Nat.mul_comm N (A i)] at hrem
  change v j ≤ X % N ∧ X % N ≤ k * v j
  omega

theorem solution (k : ℕ) (hk : 13 ≤ k)
    (v : Fin k → ℕ) (hpos : ∀ i, 0 < v i) (horder : StrictMono v)
    (hgcd : Finset.univ.gcd v = 1)
    (hsum : (∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, A.gcd v) ≤
      Nat.choose (k + 1) 2 ^ (k - 1))
    (hdiv : ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ i, d ∣ v i) :
    ∃ j : Fin k, ∃ a : Fin (v j), ∀ i : Fin k,
      let r := (((k + 1) * a.val + 1) * v i) % ((k + 1) * v j)
      v j ≤ r ∧ r ≤ k * v j := by
  classical
  by_contra hno
  have blocked (j : Fin k) (a : Fin (v j)) : ∃ i : Fin k,
      let r := (((k + 1) * a.val + 1) * v i) % ((k + 1) * v j)
      r < v j ∨ k * v j < r := by
    by_contra! h
    apply hno
    refine ⟨j, a, fun i => ?_⟩
    simpa using h i
  have hshift (j l : Fin k) (d s : ℕ) (hd : 0 < d) (_hdn : d ≤ k + 1)
      (hs : 0 < s) (_hsn : s ≤ k + 1) (a : Fin d) (b c : Fin s) :
      ∃ i : Fin k,
        let D := d * s * v j * v l
        let z := a.val * s * v j * v l + b.val * d * v l + c.val * d * v j
        let r := ((z % D) * v i) % D
        (k + 1) * r < D ∨ k * D < (k + 1) * r := by
    let D := d * s * v j * v l
    let z := a.val * s * v j * v l + b.val * d * v l + c.val * d * v j
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hs) (hpos j)) (hpos l)
    by_contra! h
    apply hno
    apply endpoint_of_grid (by omega) v hpos (Nat.mod_lt z hD)
    intro i
    simpa [D, z] using h i
  have hdiag (j : Fin k) (b : Fin (2 * v j)) : ∃ i : Fin k,
      let D := 2 * v j
      let r := (b.val * v i) % D
      (k + 1) * r < D ∨ k * D < (k + 1) * r := by
    by_contra! h
    apply hno
    apply endpoint_of_grid (by omega) v hpos b.isLt
    intro i
    simpa using h i
  suffices hpair : ∃ x y : Fin k, x < y ∧ ∃ b : Fin (v x + v y), ∀ i : Fin k,
      let D := v x + v y
      let R := (b.val * v i) % D
      D ≤ (k + 1) * R ∧ (k + 1) * R ≤ k * D by
    obtain ⟨x, y, _, b, hb⟩ := hpair
    exact hno (endpoint_of_grid (by omega) v hpos b.isLt hb)
  apply tree_resistant_pair_sum_certificate k hk v hpos horder hgcd hsum hdiv hshift hdiag
  intro j g σ p hp
  let W := (Finset.univ : Finset (Fin (v j))).filter (fun a =>
    g = 0 ∨ a.val.gcd (v j) = g)
  let B (i : Fin k) := W.filter (fun a =>
    let r := (((k + 1) * a.val + 1) * v i) % ((k + 1) * v j)
    r < v j ∨ k * v j < r)
  have hc : ∀ a ∈ W, ∃ i, a ∈ B (σ i) := by
    intro a ha
    obtain ⟨l, hl⟩ := blocked j a
    refine ⟨σ.symm l, ?_⟩
    rw [σ.apply_symm_apply]
    exact Finset.mem_filter.mpr ⟨ha, hl⟩
  exact tree_cover_bound W (fun i => B (σ i)) p hp hc
