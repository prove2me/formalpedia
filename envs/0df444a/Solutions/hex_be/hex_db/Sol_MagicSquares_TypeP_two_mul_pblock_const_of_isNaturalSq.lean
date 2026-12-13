-- Prove2me | solution 1 for MagicSquares.TypeP.two_mul_pblock_const_of_isNaturalSq
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:43:48.381323+00:00
-- url     : https://prove2.me/submissions/46fc06a0-c127-4f21-8308-ab5dc854052d

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

set_option autoImplicit false

/-!
# Counting consequences of `IsNaturalSq`

A natural square of order `n` (Lorch's zero-based convention: entries `< n^2`
and distinct) has entry multiset exactly `{0, 1, …, n^2 - 1}`.  Consequently its
total sum is `n^2 (n^2 - 1) / 2`, and — the form actually used in Lemma 4.3 —
if every cyclic `p × p` block of such a square has the same sum `K` and
`p^2 ∣ n`, then `2 K = p^2 (n^2 - 1)`.

Nothing here mentions the linear construction or the complementary property.
-/

namespace MagicSquares
namespace TypeP

open Finset

variable {n p : ℕ} [NeZero n]

/-- The entries of a natural square, read as a `Finset`, are exactly `range (n^2)`. -/
theorem image_univ_eq_range_of_isNaturalSq {M : Square n ℕ} (h : IsNaturalSq M) :
    (univ : Finset (Fin n × Fin n)).image (fun q => M q.1 q.2) = range (n ^ 2) := by
  classical
  have hinj : Function.Injective (fun q : Fin n × Fin n => M q.1 q.2) := h.2
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (h.1 q)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_univ]
    simp [Fintype.card_prod, pow_two]

/-- A natural square's entries sum to `n^2 (n^2 - 1) / 2`. -/
theorem totalSum_of_isNaturalSq {M : Square n ℕ} (h : IsNaturalSq M) :
    totalSum M = n ^ 2 * (n ^ 2 - 1) / 2 := by
  classical
  have hinj : Function.Injective (fun q : Fin n × Fin n => M q.1 q.2) := h.2
  have himg := image_univ_eq_range_of_isNaturalSq h
  have h1 : totalSum M = ∑ q : Fin n × Fin n, M q.1 q.2 := by
    rw [totalSum, Fintype.sum_prod_type]
  rw [h1, ← Finset.sum_image (f := fun x : ℕ => x) (s := (univ : Finset (Fin n × Fin n)))
    (g := fun q : Fin n × Fin n => M q.1 q.2) (fun a _ b _ hab => hinj hab), himg,
    Finset.sum_range_id]

/-- The doubled form, avoiding division by two. -/
theorem two_mul_totalSum_of_isNaturalSq {M : Square n ℕ} (h : IsNaturalSq M) :
    2 * totalSum M = n ^ 2 * (n ^ 2 - 1) := by
  classical
  have hinj : Function.Injective (fun q : Fin n × Fin n => M q.1 q.2) := h.2
  have himg := image_univ_eq_range_of_isNaturalSq h
  have h1 : totalSum M = ∑ q : Fin n × Fin n, M q.1 q.2 := by
    rw [totalSum, Fintype.sum_prod_type]
  rw [h1, ← Finset.sum_image (f := fun x : ℕ => x) (s := (univ : Finset (Fin n × Fin n)))
    (g := fun q : Fin n × Fin n => M q.1 q.2) (fun a _ b _ hab => hinj hab), himg,
    Nat.mul_comm 2, Finset.sum_range_id_mul_two]

/-- Splitting a sum over `range (Q * p)` into blocks of length `p`. -/
theorem sum_range_mul_eq_sum_range_range {A : Type*} [AddCommMonoid A] (F : ℕ → A) (Q p : ℕ) :
    ∑ i ∈ range (Q * p), F i = ∑ a ∈ range Q, ∑ c ∈ range p, F (a * p + c) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Two-dimensional version. -/
theorem sum_range_range_mul {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (Q p : ℕ) :
    ∑ i ∈ range (Q * p), ∑ j ∈ range (Q * p), F i j =
      ∑ a ∈ range Q, ∑ c ∈ range p, ∑ b ∈ range Q, ∑ d ∈ range p,
        F (a * p + c) (b * p + d) := by
  rw [sum_range_mul_eq_sum_range_range (fun i => ∑ j ∈ range (Q * p), F i j) Q p]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact Finset.sum_congr rfl (fun c _ =>
    sum_range_mul_eq_sum_range_range (fun j => F (a * p + c) j) Q p)

end TypeP
end MagicSquares
namespace MagicSquares
namespace TypeP

open Finset

variable {n p : ℕ} [NeZero n]

/-- **The constant of Lemma 4.3.**  If every cyclic `p × p` block of a natural
square has the same sum `K` and `p^2 ∣ n`, then `2 K = p^2 (n^2 - 1)`: the aligned
blocks tile the square, so `(n/p)^2 K` is the total sum `n^2(n^2-1)/2`. -/
theorem two_mul_pblock_const_of_isNaturalSq (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    {M : Square n ℕ} (hnat : IsNaturalSq M) {K : ℕ}
    (hK : ∀ i j : ℕ, ∑ a ∈ range p, ∑ b ∈ range p, M (cyc (i + a)) (cyc (j + b)) = K) :
    2 * K = p ^ 2 * (n ^ 2 - 1) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q, n = p * Q :=
    ⟨n / p, by rw [mul_comm, Nat.div_mul_cancel
      (dvd_trans (by exact ⟨p, by ring⟩ : p ∣ p ^ 2) hdvd)]⟩
  have hQ' : Q * p = n := by rw [mul_comm, hQ]
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact (NeZero.ne n) hQ
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQ0
  -- the aligned blocks tile the square
  have hstep : Q * Q * K = totalSum M := by
    have h1 : Q * Q * K = ∑ a ∈ range Q, ∑ b ∈ range Q, K := by
      simp only [sum_const, card_range, smul_eq_mul]
      ring
    have h2 : ∑ a ∈ range Q, ∑ b ∈ range Q, K =
        ∑ a ∈ range Q, ∑ b ∈ range Q, ∑ c ∈ range p, ∑ d ∈ range p,
          M (cyc (a * p + c)) (cyc (b * p + d)) := by
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      exact (hK (a * p) (b * p)).symm
    have h3 : ∑ a ∈ range Q, ∑ b ∈ range Q, ∑ c ∈ range p, ∑ d ∈ range p,
          M (cyc (a * p + c)) (cyc (b * p + d))
        = ∑ i ∈ range (Q * p), ∑ j ∈ range (Q * p), M (cyc i) (cyc j) := by
      rw [sum_range_range_mul (fun i j => M (cyc i) (cyc j)) Q p]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact Finset.sum_comm
    have h4 : ∑ i ∈ range (Q * p), ∑ j ∈ range (Q * p), M (cyc i) (cyc j)
        = totalSum M := by
      rw [hQ']
      have key : ∀ i : Fin n, ∑ j : Fin n, M i j
          = ∑ j ∈ range n, M (cyc (i : ℕ)) (cyc j) := by
        intro i
        rw [← Fin.sum_univ_eq_sum_range (fun j => M (cyc (i : ℕ)) (cyc j)) n]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [show cyc (i : ℕ) = i from cyc_eq_self i.isLt,
          show cyc (j : ℕ) = j from cyc_eq_self j.isLt]
      rw [totalSum]
      rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, M (cyc i) (cyc j)) n]
      exact Finset.sum_congr rfl (fun i _ => (key i).symm)
    rw [h1, h2, h3, h4]
  have hmain : 2 * (Q * Q * K) = Q * Q * (p ^ 2 * (n ^ 2 - 1)) := by
    rw [hstep, two_mul_totalSum_of_isNaturalSq hnat, hQ]
    ring
  refine Nat.mul_left_cancel (n := Q * Q) (by positivity) ?_
  rw [← hmain]
  ring

end TypeP
end MagicSquares

open MagicSquares MagicSquares.TypeP
open Finset

/-- Naturalness fixes the common sum of all cyclic p-by-p blocks. -/
theorem solution {n p : ℕ} [NeZero n] (hp : 0 < p) (hdvd : p ^ 2 ∣ n)
    (M : Square n ℕ) (hnat : IsNaturalSq M) (K : ℕ)
    (hK : ∀ i j : ℕ, ∑ a ∈ range p, ∑ b ∈ range p,
      M (cyc (i + a)) (cyc (j + b)) = K) :
    2 * K = p ^ 2 * (n ^ 2 - 1) :=
  MagicSquares.TypeP.two_mul_pblock_const_of_isNaturalSq hp hdvd hnat hK
