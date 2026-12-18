-- Prove2me | solution 1 for QAdviceGoodCodes.corollary_4_18
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:14:15.79002+00:00
-- url     : https://prove2.me/submissions/bcad9572-23a1-415b-be67-7f7360792eb4
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes
import Theorems.hex_c1.hex_ef.Thm_QAdviceGoodCodes_corollary_4_17

set_option autoImplicit false

open QAdviceGoodCodes Polynomial

/-- The `j`-th formal derivative is `j!` times the `j`-th Hasse derivative (evaluated at `y`). -/
lemma c418_iter_deriv_eval {F : Type} [Field F] (j : ℕ) (f : F[X]) (y : F) :
    ((⇑derivative)^[j] f).eval y = ((j.factorial : ℕ) : F) * (hasseDeriv j f).eval y := by
  have h := congrFun (factorial_smul_hasseDeriv (R := F) (k := j)) f
  rw [← h, LinearMap.smul_apply, Polynomial.eval_smul, nsmul_eq_mul]

/-- `j! ≠ 0` in `F_q` for `j < q`, `q` prime. -/
lemma c418_fact_ne_zero (q : ℕ) [hq : Fact q.Prime] (j : ℕ) (hj : j < q) :
    ((j.factorial : ℕ) : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.Prime.dvd_factorial hq.out]
  omega

/-- Coordinatewise rescaling `w_j ↦ j! · w_j` of a symbol in `F_q^λ`. -/
noncomputable def c418_scale (q lam : ℕ) (w : Fin lam → ZMod q) : Fin lam → ZMod q :=
  fun j => (((j : ℕ).factorial : ℕ) : ZMod q) * w j

lemma c418_scale_inj (q lam : ℕ) [Fact q.Prime] (hlam : lam < q) :
    Function.Injective (c418_scale q lam) := by
  intro w w' h
  funext j
  have hj := congrFun h j
  simp only [c418_scale] at hj
  exact mul_left_cancel₀ (c418_fact_ne_zero q j (by omega)) hj

/-- The evaluation points `i ↦ i + 1` enumerate `F_q` bijectively. -/
lemma c418_evalPts_bij (q : ℕ) [Fact q.Prime] : Function.Bijective (evalPts q) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [ZMod.card]⟩
  intro i i' h
  simp only [evalPts] at h
  push_cast at h
  have h2 : ((i : ℕ) : ZMod q) = ((i' : ℕ) : ZMod q) := add_right_cancel h
  have h3 := congrArg ZMod.val h2
  rw [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt i'.isLt] at h3
  exact Fin.ext h3

theorem solution :
    ∃ lam0 : ℕ, ∀ lam : ℕ, lam0 ≤ lam → ∀ (q : ℕ) [Fact q.Prime], lam ^ 5 < q → q ≤ 2 * lam ^ 5 →
      ∀ ℓ : ℝ, ℓ ≤ (2 : ℝ) ^ lam → IsListRecoverable (multCodeQ q lam) ℓ (2 * ℓ) := by
  obtain ⟨lam0, h17⟩ := QAdviceGoodCodes.corollary_4_17
  refine ⟨lam0, fun lam hlam q _ hq1 hq2 ℓ hℓ => ?_⟩
  have hLR := h17 lam hlam q hq1 hq2 ℓ hℓ
  have hlq : lam < q := by
    rcases Nat.eq_zero_or_pos lam with h | h
    · subst h
      exact (Fact.out : q.Prime).pos
    · calc lam ≤ lam ^ 5 := Nat.le_self_pow (by norm_num) lam
        _ < q := hq1
  let e : Fin q ≃ ZMod q := Equiv.ofBijective (evalPts q) (c418_evalPts_bij q)
  have hey : ∀ y, evalPts q (e.symm y) = y := fun y => e.apply_symm_apply y
  have hΦ : Function.Injective (c418_scale q lam) := c418_scale_inj q lam hlq
  unfold IsListRecoverable at hLR ⊢
  intro S hS
  let S' : ZMod q → Finset (Fin lam → ZMod q) := fun y => (S (e.symm y)).image (c418_scale q lam)
  have hcardS' : ∑ y, ((S' y).card : ℝ) = ∑ i, ((S i).card : ℝ) := by
    have hc : ∀ y, (S' y).card = (S (e.symm y)).card :=
      fun y => Finset.card_image_of_injective _ hΦ
    simp only [hc]
    exact Equiv.sum_comp e.symm (fun i => ((S i).card : ℝ))
  have hS' : (∑ y, ((S' y).card : ℝ)) / (Fintype.card (ZMod q) : ℝ) ≤ ℓ := by
    rw [hcardS', ZMod.card]
    simpa [Fintype.card_fin] using hS
  have key := hLR S' hS'
  refine le_trans ?_ key
  let T : Word (Fin q) lam (ZMod q) → Word (ZMod q) lam (ZMod q) :=
    fun c y => c418_scale q lam (c (e.symm y))
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard_of_injOn T
  · rintro c ⟨hc, hcS⟩
    refine ⟨?_, fun y => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := hc
      refine ⟨f, hf, ?_⟩
      funext y j
      simp only [T, c418_scale, formalEnc, multEnc]
      rw [c418_iter_deriv_eval, hey]
    · exact Finset.mem_image_of_mem (c418_scale q lam) (hcS (e.symm y))
  · intro c _ c' _ h
    funext i
    have := congrFun h (e i)
    simp only [T, Equiv.symm_apply_apply] at this
    exact hΦ this
