-- Prove2me | solution 1 for TolProdTest.eq_66
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:48:06.898484+00:00
-- url     : https://prove2.me/submissions/735276c2-1369-494d-9f56-fcf905ebd0d5

import Mathlib
import Definitions.hex_d1.hex_f0.Def_TolProdTest_hk

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Matrix
open scoped ComplexOrder

open TolProdTest

namespace Eq66Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Σ_i ∏_l A_{π l}(i_{π l}, i_l)`. -/
def pt {m : ℕ} (A : Fin m → Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) : ℂ :=
  ∑ i : Fin m → ι, ∏ l, A (π l) (i (π l)) (i l)

lemma pt_zero {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (0, σ)) = (A 0).trace * pt (fun j => A j.succ) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  rw [Finset.mul_sum]
  rfl

lemma pt_succ {m : ℕ} (A : Fin (m + 1) → Matrix ι ι ℂ) (q : Fin m) (σ : Equiv.Perm (Fin m)) :
    pt A (Equiv.Perm.decomposeFin.symm (q.succ, σ)) =
      pt (Function.update (fun j => A j.succ) q (A q.succ * A 0)) σ := by
  unfold pt
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => ι)), Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Fin.cons_zero, Fin.cons_succ]
  set j0 := σ.symm q with hj0
  have hσj0 : σ j0 = q := by rw [hj0, Equiv.apply_symm_apply]
  have hne : ∀ j, j ≠ j0 → σ j ≠ q := by
    intro j hj h; apply hj; rw [hj0, ← h, Equiv.symm_apply_apply]
  have hsw : ∀ j, j ≠ j0 → Equiv.swap 0 q.succ (σ j).succ = (σ j).succ := by
    intro j hj
    apply Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
    intro h; exact hne j hj (Fin.succ_injective _ h)
  have hsw0 : Equiv.swap 0 q.succ (σ j0).succ = 0 := by rw [hσj0, Equiv.swap_apply_right]
  have hL : ∀ i0 : ι, ∏ j, A (Equiv.swap 0 q.succ (σ j).succ)
      ((Fin.cons i0 i' : Fin (m + 1) → ι) (Equiv.swap 0 q.succ (σ j).succ)) (i' j) =
      A 0 i0 (i' j0) * ∏ j ∈ Finset.univ.erase j0,
        Function.update (fun j => A j.succ) q (A q.succ * A 0) (σ j) (i' (σ j)) (i' j) := by
    intro i0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hsw0, Fin.cons_zero]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : j ≠ j0 := Finset.ne_of_mem_erase hj
    rw [hsw j hj', Fin.cons_succ, Function.update_of_ne (hne j hj')]
  simp only [hL]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0), hσj0, Function.update_self,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i0 _ => ?_)
  ring

lemma pt_fin_zero (A : Fin 0 → Matrix ι ι ℂ) (π : Equiv.Perm (Fin 0)) : pt A π = 1 := by
  unfold pt
  simp

lemma conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : (U * diagonal v * star U) ^ c = U * diagonal (fun i => v i ^ c) * star U := by
  induction c with
  | zero =>
    simp only [pow_zero]
    rw [show (diagonal fun _ : ι => (1 : ℂ)) = 1 from diagonal_one, Matrix.mul_one, hU']
  | succ c ih =>
    rw [pow_succ, ih]
    have : U * diagonal (fun i => v i ^ c) * star U * (U * diagonal v * star U) =
        U * (diagonal (fun i => v i ^ c) * (star U * U) * diagonal v) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, hU, Matrix.mul_one, diagonal_mul_diagonal]
    simp only [pow_succ]

lemma tr_conj_pow (U : Matrix ι ι ℂ) (hU : star U * U = 1) (hU' : U * star U = 1) (v : ι → ℂ)
    (c : ℕ) : ((U * diagonal v * star U) ^ c).trace = ∑ i, v i ^ c := by
  rw [conj_pow U hU hU', Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]


lemma hk_eq (k : ℕ) (A : Matrix ι ι ℂ) :
    hk k A = ((k.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k), pt (fun _ => A) π := by
  unfold hk QMAPlusGap.symProj
  rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [Matrix.trace_mul_comm]
  unfold pt
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ShadowTomography.UpperBound.tensorPow,
    OptimalSpectrum.Entangled.permOp, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, mul_one, ← Equiv.prod_comp π]; simp
  · intro j _ hj; rw [if_neg hj, mul_zero]
  · simp

lemma pt_smul_const {m : ℕ} (c : ℂ) (A : Matrix ι ι ℂ) (π : Equiv.Perm (Fin m)) :
    pt (fun _ => c • A) π = c ^ m * pt (fun _ => A) π := by
  unfold pt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [Matrix.smul_apply, Finset.prod_mul_distrib, Finset.prod_const]

lemma sum_pt_one (R : ℕ) : ∀ m : ℕ, ∑ π : Equiv.Perm (Fin m),
    pt (fun _ => (1 : Matrix (Fin R) (Fin R) ℂ)) π = ((R.ascFactorial m : ℕ) : ℂ) := by
  intro m
  induction m with
  | zero => simp [pt_fin_zero]
  | succ m ih =>
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp only [pt_zero, pt_succ]
    have hupd : ∀ q : Fin m, Function.update (fun j : Fin m =>
        (fun _ : Fin (m + 1) => (1 : Matrix (Fin R) (Fin R) ℂ)) j.succ) q
        ((fun _ : Fin (m + 1) => (1 : Matrix (Fin R) (Fin R) ℂ)) q.succ *
          (fun _ : Fin (m + 1) => (1 : Matrix (Fin R) (Fin R) ℂ)) 0) =
        fun _ => (1 : Matrix (Fin R) (Fin R) ℂ) := by
      intro q; funext j
      by_cases hj : j = q
      · subst hj; rw [Function.update_self, Matrix.mul_one]
      · rw [Function.update_of_ne hj]
    simp only [hupd]
    rw [← Finset.mul_sum, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Matrix.trace_one, Fintype.card_fin, Nat.ascFactorial_succ]
    push_cast; ring

lemma trace_bound {D : ℕ} (R : ℕ) (hR : 1 ≤ R) (σ : Matrix (Fin D) (Fin D) ℂ) (hσ : σ.PosSemidef)
    (hσR : ((R : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ) - σ).PosSemidef) (htr : σ.trace.re ≤ 1)
    (e : ℕ) (he : 1 ≤ e) :
    ∃ a : ℝ, (σ ^ e).trace = a ∧ 0 ≤ a ∧ a ≤ ((R : ℝ)⁻¹) ^ (e - 1) := by
  have hH := hσ.1
  set U := (hH.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) with hU
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set lam := hH.eigenvalues with hlam
  have hspec : σ = U * diagonal (fun i => (lam i : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]; rfl
  have hl0 : ∀ i, 0 ≤ lam i := fun i => hσ.eigenvalues_nonneg i
  have hlsum : ∑ i, lam i ≤ 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [← hlam] at h
    have h' := congrArg Complex.re h
    simp only [Complex.re_sum, Complex.ofReal_re, RCLike.ofReal_re] at h'
    have h'' : ∑ i, lam i = σ.trace.re := by
      rw [h']; refine Finset.sum_congr rfl (fun i _ => ?_); simp
    linarith
  have hlR : ∀ i, lam i ≤ (R : ℝ)⁻¹ := by
    intro i
    have hP := hσR.conjTranspose_mul_mul_same U
    have hd := Complex.nonneg_iff.1 (hP.diag_nonneg (i := i))
    have hcalc : (Uᴴ * ((R : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ) - σ) * U) i i =
        (R : ℂ)⁻¹ - (lam i : ℂ) := by
      rw [hspec]
      have : Uᴴ * ((R : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ) - U * diagonal (fun i => (lam i : ℂ)) * star U) * U =
          (R : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ) - diagonal (fun i => (lam i : ℂ)) := by
        rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU1]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      rw [this]
      simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
    rw [hcalc] at hd
    have := hd.1
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    have hRre : ((R : ℂ)⁻¹).re = (R : ℝ)⁻¹ := by
      rw [show (R : ℂ) = ((R : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_inv, Complex.ofReal_re]
    linarith
  clear_value U lam
  subst hspec
  rw [tr_conj_pow U hU1 hU2]
  refine ⟨∑ i, lam i ^ e, by push_cast; rfl, Finset.sum_nonneg (fun i _ => pow_nonneg (hl0 i) _), ?_⟩
  have hR0 : (0 : ℝ) ≤ (R : ℝ)⁻¹ := by positivity
  calc ∑ i, lam i ^ e = ∑ i, lam i * lam i ^ (e - 1) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← pow_succ']; congr 1; omega
    _ ≤ ∑ i, lam i * ((R : ℝ)⁻¹) ^ (e - 1) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl0 i) (hlR i) _) (hl0 i)
    _ = (∑ i, lam i) * ((R : ℝ)⁻¹) ^ (e - 1) := by rw [Finset.sum_mul]
    _ ≤ 1 * ((R : ℝ)⁻¹) ^ (e - 1) := mul_le_mul_of_nonneg_right hlsum (by positivity)
    _ = ((R : ℝ)⁻¹) ^ (e - 1) := one_mul _

lemma trace_scaled_one (R : ℕ) (hR : 1 ≤ R) (e : ℕ) (he : 1 ≤ e) :
    (((R : ℂ)⁻¹ • (1 : Matrix (Fin R) (Fin R) ℂ)) ^ e).trace = ((((R : ℝ)⁻¹) ^ (e - 1) : ℝ) : ℂ) := by
  rw [smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast (by omega : R ≠ 0)
  push_cast
  rw [show e = (e - 1) + 1 by omega, pow_succ]
  simp only [Nat.add_sub_cancel]
  field_simp

lemma pt_compare {D : ℕ} (R : ℕ) (hR : 1 ≤ R) (σ : Matrix (Fin D) (Fin D) ℂ) (hσ : σ.PosSemidef)
    (hσR : ((R : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ) - σ).PosSemidef) (htr : σ.trace.re ≤ 1) :
    ∀ (m : ℕ) (e : Fin m → ℕ), (∀ l, 1 ≤ e l) → ∀ π : Equiv.Perm (Fin m),
      ∃ x y : ℝ, pt (fun l => σ ^ e l) π = x ∧
        pt (fun l => ((R : ℂ)⁻¹ • (1 : Matrix (Fin R) (Fin R) ℂ)) ^ e l) π = y ∧ 0 ≤ x ∧ x ≤ y := by
  intro m
  induction m with
  | zero => intro e _ π; exact ⟨1, 1, by rw [pt_fin_zero]; simp, by rw [pt_fin_zero]; simp, zero_le_one, le_rfl⟩
  | succ m ih =>
    intro e he π'
    obtain ⟨⟨p, π⟩, rfl⟩ : ∃ x, Equiv.Perm.decomposeFin.symm x = π' :=
      Equiv.Perm.decomposeFin.symm.surjective π'
    refine Fin.cases ?_ (fun q => ?_) p
    · rw [pt_zero, pt_zero]
      obtain ⟨x', y', hx', hy', hx0, hxy⟩ := ih (fun j => e j.succ) (fun j => he j.succ) π
      obtain ⟨a, ha, ha0, hab⟩ := trace_bound R hR σ hσ hσR htr (e 0) (he 0)
      refine ⟨a * x', ((R : ℝ)⁻¹) ^ (e 0 - 1) * y', ?_, ?_, mul_nonneg ha0 hx0, ?_⟩
      · rw [ha, hx']; push_cast; ring
      · rw [trace_scaled_one R hR (e 0) (he 0), hy']; push_cast; ring
      · have hb0 : (0 : ℝ) ≤ ((R : ℝ)⁻¹) ^ (e 0 - 1) := by positivity
        exact mul_le_mul hab hxy hx0 hb0
    · rw [pt_succ, pt_succ]
      set e' : Fin m → ℕ := Function.update (fun j => e j.succ) q (e q.succ + e 0) with he'
      have he'1 : ∀ l, 1 ≤ e' l := by
        intro l
        by_cases hl : l = q
        · subst hl; rw [he', Function.update_self]; have := he 0; omega
        · rw [he', Function.update_of_ne hl]; exact he l.succ
      have hA : Function.update (fun j => (fun l => σ ^ e l) j.succ) q
          ((fun l => σ ^ e l) q.succ * (fun l => σ ^ e l) 0) = fun l => σ ^ e' l := by
        funext j
        by_cases hj : j = q
        · subst hj; rw [Function.update_self, he', Function.update_self, pow_add]
        · rw [Function.update_of_ne hj, he', Function.update_of_ne hj]
      have hB : Function.update (fun j => (fun l => ((R : ℂ)⁻¹ • (1 : Matrix (Fin R) (Fin R) ℂ)) ^ e l) j.succ) q
          ((fun l => ((R : ℂ)⁻¹ • (1 : Matrix (Fin R) (Fin R) ℂ)) ^ e l) q.succ *
            (fun l => ((R : ℂ)⁻¹ • (1 : Matrix (Fin R) (Fin R) ℂ)) ^ e l) 0) =
          fun l => ((R : ℂ)⁻¹ • (1 : Matrix (Fin R) (Fin R) ℂ)) ^ e' l := by
        funext j
        by_cases hj : j = q
        · subst hj; rw [Function.update_self, he', Function.update_self, pow_add]
        · rw [Function.update_of_ne hj, he', Function.update_of_ne hj]
      rw [hA, hB]
      exact ih e' he'1 π

end Eq66Aux

open Eq66Aux

theorem solution (D R k : ℕ) (hD : 1 ≤ D) (hR : 1 ≤ R) (hk1 : 1 ≤ k) (σ : Matrix (Fin D) (Fin D) ℂ)
    (hσ : σ.PosSemidef)
    (hσR : ((R : ℂ)⁻¹ • (1 : Matrix (Fin D) (Fin D) ℂ) - σ).PosSemidef)
    (htr : σ.trace.re ≤ 1) :
    (hk k σ).re ≤ (Nat.choose (k + R - 1) k : ℝ) / (R : ℝ) ^ k := by
  rw [hk_eq]
  have hcomp := pt_compare R hR σ hσ hσR htr k (fun _ => 1) (fun _ => le_rfl)
  choose x y hx hy hx0 hxy using hcomp
  have h1 : ∀ π, pt (fun _ => σ) π = x π := fun π => by
    rw [← hx π]; congr 1; funext l; rw [pow_one]
  have h2 : ∀ π, pt (fun _ => ((R : ℂ)⁻¹ • (1 : Matrix (Fin R) (Fin R) ℂ))) π = y π := fun π => by
    rw [← hy π]; congr 1; funext l; rw [pow_one]
  have hsy : ∑ π : Equiv.Perm (Fin k), (y π : ℂ) = ((R : ℂ)⁻¹) ^ k * ((R.ascFactorial k : ℕ) : ℂ) := by
    simp only [← h2, pt_smul_const]
    rw [← Finset.mul_sum, sum_pt_one]
  have hsy' : ∑ π : Equiv.Perm (Fin k), y π = ((R : ℝ)⁻¹) ^ k * (R.ascFactorial k : ℝ) := by
    have := congrArg Complex.re hsy
    rw [Complex.re_sum] at this
    simp only [Complex.ofReal_re] at this
    rw [this]
    rw [show ((R : ℂ)⁻¹) ^ k * ((R.ascFactorial k : ℕ) : ℂ) =
        ((((R : ℝ)⁻¹) ^ k * (R.ascFactorial k : ℝ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  simp only [h1]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hR0 : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  calc ((k.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin k), x π
      ≤ ((k.factorial : ℝ))⁻¹ * ∑ π : Equiv.Perm (Fin k), y π :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun π _ => hxy π)) (by positivity)
    _ = (Nat.choose (k + R - 1) k : ℝ) / (R : ℝ) ^ k := by
        rw [hsy', Nat.ascFactorial_eq_factorial_mul_choose']
        rw [show R + k - 1 = k + R - 1 by omega]
        push_cast
        field_simp
        rw [one_div, inv_pow]
        field_simp
