-- Prove2me | solution 1 for WernerTwoCopy.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-16T16:44:21.743238+00:00
-- url     : https://prove2.me/submissions/81aae045-b4f9-4c46-9d2b-e19c9e8c99a5

import Mathlib
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner
import Definitions.hex_53.hex_96.Def_WernerTwoCopy_Werner
import Definitions.hex_23.hex_45.Def_WernerTwoCopy_Distill

open Matrix WernerTwoCopy
open scoped ComplexOrder

noncomputable section
namespace WCriterion

variable {d : ℕ}

abbrev Pair (d : ℕ) := Fin d × Fin d

def normal (d : ℕ) (α : ℝ) : ℝ := ((d : ℝ) ^ 2 + α * d)⁻¹

lemma normal_pos (hd : 2 ≤ d) {α : ℝ} (hα : -1 ≤ α) : 0 < normal d α := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold normal
  apply inv_pos.mpr
  rw [sq, ← add_mul]
  exact mul_pos (by linarith) (by linarith)

def diagSum (f : Pair d → ℂ) : ℂ := ∑ i, f (i, i)

/-- The quadratic form of one partially transposed copy, in polarized form. -/
lemma pair (α : ℝ) (f g : Pair d → ℂ) :
    (∑ x, star (f x) * ∑ y, partialTransposeB (werner d α) x y * g y) =
    (normal d α : ℂ) * ((∑ x, star (f x) * g x) + α * (star (diagSum f) * diagSum g)) := by
  let s : Pair d → ℂ := fun x => if x.1 = x.2 then 1 else 0
  have hs (v : Pair d → ℂ) : ∑ x, s x * v x = diagSum v := by
    simp [s, Fintype.sum_prod_type, ite_mul, diagSum]
  have hM (x y : Pair d) : partialTransposeB (werner d α) x y =
      (normal d α : ℂ) * ((if x = y then 1 else 0) + α * (s x * s y)) := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,e⟩
    simp only [partialTransposeB, werner, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.one_apply, WernerTwoCopy.flip, Prod.mk.injEq, normal,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, s, eq_comm (a := e)]
    by_cases h : a = b <;> simp [h]
  have hact (x : Pair d) : (∑ y, partialTransposeB (werner d α) x y * g y) =
      (normal d α : ℂ) * (g x + α * (s x * diagSum g)) := by
    simp_rw [hM, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
    simp [ite_mul, mul_assoc, ← Finset.mul_sum, hs]
  have hh (x : Pair d) : star (f x) * (∑ y, partialTransposeB (werner d α) x y * g y) =
      (normal d α : ℂ) * (star (f x) * g x + α * ((s x * star (f x)) * diagSum g)) := by
    rw [hact]
    ring
  have hs' : (∑ x, s x * star (f x)) = star (diagSum f) := by
    rw [hs]
    simp [diagSum, star_sum]
  simp_rw [hh, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hs']

lemma star_square (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact Complex.conj_mul' z

/-- Contract the second copy before the first, retaining the trace terms. -/
private theorem two (α : ℝ) (v : Pair d → Pair d → ℂ) :
    let M := partialTransposeB (werner d α)
    let u := fun x => diagSum (v x)
    (∑ x, ∑ y, star (v x y) * ∑ z, ∑ w, M x z * M y w * v z w) =
      (normal d α : ℂ) ^ 2 *
        ((∑ x, ∑ y, star (v x y) * v x y) +
          α * ((∑ y, star (diagSum (fun x => v x y)) * diagSum (fun x => v x y)) +
            (∑ x, star (u x) * u x)) + (α : ℂ) ^ 2 * (star (diagSum u) * diagSum u)) := by
  intro M u
  let b := (normal d α : ℂ)
  have row (x : Pair d) :
      (∑ y, star (v x y) * ∑ z, ∑ w, M x z * M y w * v z w) =
      b * ((∑ y, star (v x y) * ∑ z, M x z * v z y) +
        α * (star (u x) * ∑ z, M x z * u z)) := by
    calc
      _ = ∑ z, M x z * (∑ y, star (v x y) * ∑ w, M y w * v z w) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro w _
        ring
      _ = ∑ z, b * ((∑ y, star (v x y) * (M x z * v z y)) +
          α * (star (u x) * (M x z * u z))) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [show (∑ y, star (v x y) * ∑ w, M y w * v z w) =
            b * ((∑ y, star (v x y) * v z y) + α * (star (u x) * u z))
          from pair α (v x) (v z)]
        have hz : (∑ y, star (v x y) * (M x z * v z y)) =
            M x z * ∑ y, star (v x y) * v z y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hz]
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
  simp_rw [row, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [show ∀ f : Pair d → ℂ, (∑ x, star (f x) * ∑ z, M x z * f z) =
    b * ((∑ x, star (f x) * f x) + α * (star (diagSum f) * diagSum f)) from
      fun f => pair α f f]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  dsimp [b]
  ring

def regroup (ψ : (Fin 2 → Pair d) → ℂ) : Matrix (Pair d) (Pair d) ℂ :=
  reindex (finTwoArrowEquiv _) (finTwoArrowEquiv _) (coeffMatrix ψ)

lemma rank_regroup (ψ : (Fin 2 → Pair d) → ℂ) :
    (regroup ψ).rank = (coeffMatrix ψ).rank := rank_reindex _ _ _

private lemma regroup_surjective (C : Matrix (Pair d) (Pair d) ℂ) :
    ∃ ψ, regroup ψ = C := by
  exact ⟨fun t => C ((t 0).1, (t 1).1) ((t 0).2, (t 1).2), rfl⟩

private lemma sum_two (f : (Fin 2 → Pair d) → ℂ) :
    ∑ t, f t = ∑ x : Pair d, ∑ y : Pair d, f ![x, y] := by
  rw [← (finTwoArrowEquiv (Pair d)).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

/-- In regrouped coordinates the four contributions are the identity, the two
partial traces and the full trace. -/
theorem expectation (α : ℝ) (ψ : (Fin 2 → Pair d) → ℂ) :
    let C := regroup ψ
    (star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 2 *ᵥ ψ)).re =
      normal d α ^ 2 * (frobSq C + α * (frobSq (tr1 C) + frobSq (tr2 C)) +
        α ^ 2 * ‖C.trace‖ ^ 2) := by
  intro C
  let v : Pair d → Pair d → ℂ := fun x y => ψ ![x, y]
  have hv (x y : Pair d) : v x y = C (x.1, y.1) (x.2, y.2) := by
    change ψ ![x, y] = ψ (fun k => (![x.1, y.1] k, ![x.2, y.2] k))
    congr 1
    funext k
    fin_cases k <;> rfl
  have h1 (y : Pair d) : diagSum (fun x => v x y) = tr1 C y.1 y.2 := by
    simp only [diagSum, tr1, hv]
  have h2 (x : Pair d) : diagSum (v x) = tr2 C x.1 x.2 := by
    simp only [diagSum, tr2, hv]
  have ht : diagSum (fun x => diagSum (v x)) = C.trace := by
    simp [diagSum, hv, Matrix.trace, Fintype.sum_prod_type]
  have hF : (∑ x, ∑ y, ‖v x y‖ ^ 2) = frobSq C := by
    unfold frobSq
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _)
    intro x
    rw [hv]
    rfl
  have h : (star ψ ⬝ᵥ (kronPow (partialTransposeB (werner d α)) 2 *ᵥ ψ)) =
      ((normal d α ^ 2 * (frobSq C + α * (frobSq (tr1 C) + frobSq (tr2 C)) +
        α ^ 2 * ‖C.trace‖ ^ 2) : ℝ) : ℂ) := by
    unfold Matrix.mulVec dotProduct
    simp only [Pi.star_apply, sum_two, kronPow, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h0 := two α v
    dsimp only at h0
    rw [h0, ht]
    simp only [h1, h2, star_square, ← Complex.ofReal_sum, hF]
    simp only [Fintype.sum_prod_type, frobSq, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

/-- The criterion before division by the magnitude of the Werner parameter. -/
theorem test (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) :
    ¬ TwoCopyDistillable (werner d α) ↔
      ∀ C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, C.rank ≤ 2 →
        0 ≤ frobSq C + α * (frobSq (tr1 C) + frobSq (tr2 C)) + α ^ 2 * ‖C.trace‖ ^ 2 := by
  have hp := pow_pos (normal_pos hd hα1) 2
  simp only [TwoCopyDistillable, NCopyDistillable, not_exists, not_and, not_lt]
  constructor
  · intro h C hc
    obtain ⟨ψ, rfl⟩ := regroup_surjective C
    rw [rank_regroup] at hc
    have hh := h ψ hc
    rw [expectation] at hh
    exact nonneg_of_mul_nonneg_right hh hp
  · intro h ψ hc
    rw [expectation]
    apply mul_nonneg hp.le
    exact h (regroup ψ) (by rwa [rank_regroup])

end WCriterion
end
theorem solution (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα1 : -1 ≤ α) (hα0 : α < 0) :
    ¬ TwoCopyDistillable (werner d α) ↔
      ∀ C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, C.rank ≤ 2 →
        frobSq (tr1 C) + frobSq (tr2 C) ≤ (1 / |α|) * frobSq C + |α| * ‖C.trace‖ ^ 2 := by
  rw [WCriterion.test d hd α hα1, abs_of_neg hα0]
  apply forall_congr'
  intro C
  apply forall_congr'
  intro _
  conv_rhs =>
    rw [← mul_le_mul_iff_right₀ (neg_pos.mpr hα0)]
    rhs
    rw [mul_add, ← mul_assoc,
      mul_one_div_cancel (ne_of_gt (neg_pos.mpr hα0))]
  constructor <;> intro h <;> linarith
