-- Prove2me | solution 1 for Gram.MatrixProof.main
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:48:01.015224+00:00
-- url     : https://prove2.me/submissions/1f7e4743-76f5-4f51-a61d-7e64b5b6e39b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_35.hex_3c.Def_GramFrameMatrixModel
import Theorems.hex_c0.hex_79.Thm_Gram_optimal_exists
import Theorems.hex_72.hex_3a.Thm_Gram_optimal_compress
import Theorems.hex_f6.hex_c1.Thm_Gram_Optimal_reference_dual
set_option autoImplicit false
open Gram Gram.MatrixProof
variable {I : Type} [Fintype I] [DecidableEq I]
theorem solution (k : ℕ) (hk : 2 ≤ k) (A : Mat I) (ha : PSD A) (hn : A ≠ 0) :
    Fintype.card (Sym I (2*k)) = Nat.choose (Fintype.card I + 2*k - 1) (2*k) ∧
    ∃ (U : Mat I) (l b : I → ℝ) (L : ℝ) (p : Sym I (2*k) → ℝ) (X : Sym I (2*k) → I → ℝ),
      Orth U ∧ (∀ i, 0 ≤ l i) ∧ (∀ x, bil A x x = rad l (act U x)) ∧
      WithMatrix A p X ∧ energy (2*k) p X = L ∧ Optimal k l b L p (act U ∘ X) ∧
      (∀ (S : Type) [Fintype S] (w : S → ℝ) (Z : S → I → ℝ), Ref k w Z →
        L = (obj k w Z b)⁻¹ ∧ ∀ y, dot l y = 1 → obj k w Z b ≤ obj k w Z y) ∧
      ∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), WithMatrix A q Y →
        L ≤ energy (2*k) q Y ∧
        (energy (2*k) q Y = L ↔ moment (2*k) q (act U ∘ Y) = moment (2*k) p (act U ∘ X)) ∧
        (energy (2*k) q Y - L = gap (2*k) q (act U ∘ Y) p (act U ∘ X) +
          2 * L * ∑ t, q t * (rad b (act U (Y t))^k - 1 - k * (rad b (act U (Y t))-1))) ∧
        gap (2*k) q (act U ∘ Y) p (act U ∘ X) +
          2*L*((k:ℝ)-1) * (∑ t, q t * (rad b (act U (Y t))-1)^2) ≤ energy (2*k) q Y - L := by
  have key : ∀ (A : Matrix I I ℝ), A.IsHermitian →
      ∃ b : I → I → ℝ, ∃ l : I → ℝ,
        (∀ j k, ∑ i, b j i * b k i = if j = k then 1 else 0) ∧
        (∀ x y : I → ℝ, ∑ j, (∑ i, b j i * x i) * (∑ i, b j i * y i) = ∑ i, x i * y i) ∧
        (∀ j i, ∑ k, A i k * b j k = l j * b j i) := by
    intro A hA
    refine ⟨fun j i => hA.eigenvectorBasis j i, fun j => hA.eigenvalues j, ?_, ?_, ?_⟩
    · intro j k
      have := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal j k
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
      simpa [mul_comm] using this
    · intro x y
      have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at this
      simpa [mul_comm] using this
    · intro j i
      have := congrFun (hA.mulVec_eigenvectorBasis j) i
      simpa [Matrix.mulVec, dotProduct] using this



  have diag : ∃ (U : Mat I) (l : I → ℝ), Orth U ∧ (∀ i, 0 ≤ l i) ∧
      ∀ x, bil A x x = rad l (act U x) := by
    have hH : (Matrix.of A).IsHermitian := by
      ext i j
      simp [Matrix.conjTranspose_apply, ha.1 i j]
    obtain ⟨b, l, hO, hP, hE⟩ := key (Matrix.of A) hH
    have hE' : ∀ j i, ∑ k, A i k * b j k = l j * b j i := hE
    have hdot : ∀ (j : I) (x : I → ℝ), act b x j = ∑ i, b j i * x i := fun j x => rfl
    have hrec : ∀ (x : I → ℝ) (i : I), x i = ∑ j, (∑ k, b j k * x k) * b j i := by
      intro x i
      have := hP x (Pi.single i 1)
      simp [Pi.single_apply] at this
      rw [← this]
    refine ⟨b, l, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y
      simp only [Gram.dot, hdot]
      exact hP x y
    · intro x y
      simp only [Gram.dot, back]
      have : ∀ i, (∑ j, x j * b j i) * (∑ k, y k * b k i)
          = ∑ j, ∑ k, x j * y k * (b j i * b k i) := by
        intro i
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hO]
      simp
    · intro j
      have h1 : l j = bil A (b j) (b j) := by
        have h2 : bil A (b j) (b j) = ∑ i, b j i * (l j * b j i) := by
          unfold bil act Gram.dot
          refine Finset.sum_congr rfl fun i _ => ?_
          show b j i * (∑ k, A i k * b j k) = _
          rw [hE']
        have h3 := hO j j
        rw [h2]
        calc l j = l j * ∑ i, b j i * b j i := by rw [h3]; simp
          _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]; exact ha.2 _
    · intro x
      unfold bil rad
      simp only [Gram.dot, act, hdot]
      set c : I → ℝ := fun j => ∑ k, b j k * x k with hc
      have hAx : ∀ i, ∑ k, A i k * x k = ∑ j, c j * (l j * b j i) := by
        intro i
        calc ∑ k, A i k * x k
            = ∑ k, A i k * ∑ j, c j * b j k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← hrec x k]
          _ = ∑ k, ∑ j, c j * (A i k * b j k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j, ∑ k, c j * (A i k * b j k) := Finset.sum_comm
          _ = ∑ j, c j * (l j * b j i) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum, hE']
      have : ∀ i, x i * ∑ k, A i k * x k = ∑ j, l j * c j * (x i * b j i) := by
        intro i
        rw [hAx, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      have : ∑ i, x i * b j i = c j := by
        rw [hc]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this]; ring
  obtain ⟨U, l, hU, hl, hbil⟩ := diag
  have hadj1 : ∀ u x : I → ℝ, dot (act U u) x = dot u (back U x) := by
    intro u x
    simp only [dot, act, back]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hadj2 : ∀ u x : I → ℝ, dot (back U u) x = dot u (act U x) := by
    intro u x
    simp only [dot, act, back]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hdsingle : ∀ (z : I → ℝ) (i : I), dot z (Pi.single i 1) = z i := by
    intro z i
    simp [dot, Pi.single_apply]
  have hactback : ∀ x, act U (back U x) = x := by
    intro x
    funext i
    rw [← hdsingle (act U (back U x)) i, hadj1, hU.2, hdsingle]
  have hbackact : ∀ x, back U (act U x) = x := by
    intro x
    funext i
    rw [← hdsingle (back U (act U x)) i, hadj2, ← hdsingle x i]
    exact hU.1 _ _
  have hform : ∀ (S : Type) [Fintype S] (p : S → ℝ) (X : S → I → ℝ) (x : I → ℝ) (n : ℕ),
      form n p (act U ∘ X) (act U x) = form n p X x := by
    intro S _ p X x n
    simp only [form, Function.comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hU.1]
  have henergy : ∀ (S : Type) [Fintype S] (p : S → ℝ) (X : S → I → ℝ) (n : ℕ),
      energy n p (act U ∘ X) = energy n p X := by
    intro S _ p X n
    simp only [energy, Function.comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hform S p X (X s) n]
  have hfit : ∀ (S : Type) [Fintype S] (p : S → ℝ) (X : S → I → ℝ),
      WithMatrix A p X ↔ Fits l p (act U ∘ X) := by
    intro S _ p X
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun x => ?_⟩
      have := hform S p X (back U x) 2
      rw [hactback] at this
      rw [this, h3, hbil, hactback]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun x => ?_⟩
      rw [← hform S p X x 2, h3, hbil]
  have hpos : ∃ i, 0 < l i := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ i, l i = 0 := fun i => le_antisymm (hcon i) (hl i)
    have h0 : ∀ x, bil A x x = 0 := by
      intro x
      rw [hbil]; simp [rad, hz]
    apply hn
    funext i j
    have := h0 (fun a => (if a = i then 1 else 0) + (if a = j then 1 else 0))
    have hs := ha.1 i j
    have hii := h0 (Pi.single i 1)
    have hjj := h0 (Pi.single j 1)
    simp [bil, dot, act, Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum, Pi.single_apply] at this hii hjj
    show A i j = 0
    linarith
  obtain ⟨T, _, b, L, q, Y, hopt⟩ := Gram.optimal_exists k hk l hl hpos
  obtain ⟨q', Y', hopt'⟩ := Gram.optimal_compress k hk hopt
  refine ⟨?_, U, l, b, L, q', back U ∘ Y', hU, hl, hbil, ?_⟩
  · rw [Sym.card_sym_eq_choose]
  have hXY : act U ∘ (back U ∘ Y') = Y' := by
    funext t; simp [Function.comp, hactback]
  rw [hXY]
  have hW : WithMatrix A q' (back U ∘ Y') := by
    rw [hfit, hXY]; exact hopt'.2.2.2.1
  refine ⟨hW, ?_, hopt', ?_, ?_⟩
  · rw [← henergy, hXY]; exact hopt'.2.2.2.2.1
  · intro S _ w Z R
    exact Gram.Optimal.reference_dual hk hopt' R
  · intro T' _ q2 Y2 hq2
    have hF := (hfit T' q2 Y2).1 hq2
    have hh := hopt'.2.2.2.2.2 T' q2 (act U ∘ Y2) hF
    rw [henergy] at hh
    exact hh
