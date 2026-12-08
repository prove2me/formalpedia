-- Prove2me | solution 1 for Sabau2026.prop1a
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:36:52.924571+00:00
-- url     : https://prove2.me/submissions/b08ac531-2f56-420b-9ea2-818d8ce96bea

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

/- Solution for Sabau2026.prop1a (Sabau 2026, mission c809ee36). Library reused from our own archived
   proofs ~/prove2me-proofs/2026-12-08_sabau-ltn-counterexample/Sabau2026_proofs.lean (Apache 2.0). -/

/-! Proofs for Sabău (2026), arXiv:2612.10134: Proposition 1 and supporting lemmas. -/

namespace Sabau2026
open Matrix Polynomial



theorem det_W0 : W0.det = -404681 / 4000 := by
  rw [Matrix.det_fin_three]; simp [W0]; norm_num

theorem xstar_fixed : W0 *ᵥ xstar + d0 = xstar ∧ ∀ i, 0 < xstar i := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [W0, d0, xstar] <;> norm_num
  · intro i; fin_cases i <;> simp [xstar]

theorem section_param (x : Fin 3 → ℝ) :
    (W0 *ᵥ x + d0) 0 = 0 ↔ ∃ s₁ s₂ : ℝ, x = ![0, 0, 6/19] + s₁ • ![1, -3, 0] + s₂ • ![1, 0, 2] := by
  constructor
  · intro h
    simp [W0, d0, dotProduct, Fin.sum_univ_three] at h
    refine ⟨-x 1 / 3, x 0 + x 1 / 3, ?_⟩
    ext i; fin_cases i <;> simp <;> linarith
  · rintro ⟨s₁, s₂, rfl⟩
    simp [W0, d0]; ring_nf

theorem equilibrium_unique (x : Fin 3 → ℝ) : IsEquilibrium W0 d0 x ↔ x = xstar := by
  constructor
  · intro h
    have h' : ∀ i, x i = max ((W0 *ᵥ x) i + d0 i) 0 := by
      intro i; have := congrFun h i; simp [field, relu] at this; linarith
    have e0 := h' 0; have e1 := h' 1; have e2 := h' 2
    simp [W0, d0, dotProduct, Fin.sum_univ_three] at e0 e1 e2
    rw [max_def] at e0 e1 e2
    have hx : x = ![x 0, x 1, x 2] := by ext i; fin_cases i <;> rfl
    rw [hx]; simp only [xstar]
    split_ifs at e0 e1 e2 <;>
    first
    | (exfalso; linarith)
    | (ext i; fin_cases i <;> simp <;> linarith)
  · rintro rfl
    have := xstar_fixed
    ext i; simp only [field, relu, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    have h1 := congrFun this.1 i; simp only [Pi.add_apply] at h1
    rw [h1, max_eq_left (this.2 i).le]; ring



lemma J_cases (J : Finset (Fin 3)) (h : J.Nonempty) :
    J = {0} ∨ J = {1} ∨ J = {2} ∨ J = {0, 1} ∨ J = {0, 2} ∨ J = {1, 2} ∨ J = {0, 1, 2} := by
  revert J; decide

lemma det_principal_eq {k : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (J : Finset (Fin 3))
    (l : Fin k → Fin 3) (e : Fin k ≃ J) (he : ∀ i, (e i : Fin 3) = l i) :
    (principal A J).det = (A.submatrix l l).det := by
  rw [← det_submatrix_equiv_self e]; congr 1; ext i j; simp [principal, he]

lemma spectrum_principal_eq {k : ℕ} (A : Matrix (Fin 3) (Fin 3) ℝ) (J : Finset (Fin 3))
    (l : Fin k → Fin 3) (e : Fin k ≃ J) (he : ∀ i, (e i : Fin 3) = l i) :
    spectrum ℂ ((principal A J).map (algebraMap ℝ ℂ)) =
      spectrum ℂ ((A.submatrix l l).map (algebraMap ℝ ℂ)) := by
  rw [← AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm)]
  congr 1; ext i j; simp [principal, he]

noncomputable def e1 (a : Fin 3) : Fin 1 ≃ ({a} : Finset (Fin 3)) :=
  Equiv.ofBijective (fun _ => ⟨a, by simp⟩) (by
    constructor
    · intro i j _; exact Subsingleton.elim i j
    · rintro ⟨x, hx⟩; simp at hx; subst hx; exact ⟨0, rfl⟩)

noncomputable def e2 (a b : Fin 3) (hab : a ≠ b) : Fin 2 ≃ ({a, b} : Finset (Fin 3)) :=
  Equiv.ofBijective (fun i => ⟨![a, b] i, by fin_cases i <;> simp⟩) (by
    constructor
    · intro i j hij; simp only [Subtype.mk.injEq] at hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · rintro ⟨x, hx⟩; simp at hx; rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩)

noncomputable def e3 : Fin 3 ≃ ({0, 1, 2} : Finset (Fin 3)) :=
  Equiv.ofBijective (fun i => ⟨i, by fin_cases i <;> simp⟩) (by
    constructor
    · intro i j hij; simpa using hij
    · rintro ⟨x, hx⟩; exact ⟨x, rfl⟩)

theorem sab_prop1b_P : IsPMatrix (1 - W0) := by
  intro J hJ
  rcases J_cases J hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [det_principal_eq _ _ ![0] (e1 0) (fun i => by fin_cases i; rfl)]
    rw [det_fin_one]; simp [W0]; norm_num
  · rw [det_principal_eq _ _ ![1] (e1 1) (fun i => by fin_cases i; rfl)]
    rw [det_fin_one]; simp [W0]; norm_num
  · rw [det_principal_eq _ _ ![2] (e1 2) (fun i => by fin_cases i; rfl)]
    rw [det_fin_one]; simp [W0]; norm_num
  · rw [det_principal_eq _ _ ![0, 1] (e2 0 1 (by decide)) (fun i => by fin_cases i <;> rfl)]
    rw [det_fin_two]; simp [W0, one_apply]; norm_num
  · rw [det_principal_eq _ _ ![0, 2] (e2 0 2 (by decide)) (fun i => by fin_cases i <;> rfl)]
    rw [det_fin_two]; simp [W0, one_apply]; norm_num
  · rw [det_principal_eq _ _ ![1, 2] (e2 1 2 (by decide)) (fun i => by fin_cases i <;> rfl)]
    rw [det_fin_two]; simp [W0, one_apply]; norm_num
  · rw [det_principal_eq _ _ ![0, 1, 2] e3 (fun i => by fin_cases i <;> rfl)]
    rw [det_fin_three]; simp [W0, one_apply]; norm_num


lemma sigma_cases (σ : Fin 3 → Bool) : σ = ![σ 0, σ 1, σ 2] := by
  ext i; fin_cases i <;> rfl

theorem prop1b_assumption1 : Assumption1 W0 := by
  refine ⟨?_, ?_⟩
  · rw [det_fin_three]; simp [W0]; norm_num
  · intro σ; rw [sigma_cases σ]
    cases σ 0 <;> cases σ 1 <;> cases σ 2 <;>
      (rw [det_fin_three]; simp [W0, diagOf, one_apply, mul_apply, Fin.sum_univ_three] <;> norm_num)

theorem modes_invertible (σ : Fin 3 → Bool) : (-1 + diagOf σ * W0).det ≠ 0 := by
  rw [sigma_cases σ]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;>
    (rw [det_fin_three]; simp [W0, diagOf, one_apply, mul_apply, Fin.sum_univ_three] <;> norm_num)

lemma mem_spectrum_fin {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) (μ : ℂ) :
    μ ∈ spectrum ℂ B ↔ (diagonal (fun _ => μ) - B).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.algebraMap_eq_diagonal]; rfl


lemma quad_re_neg (μ : ℂ) (b c : ℝ) (hb : 0 < b) (hc : 0 < c)
    (h : μ ^ 2 + b * μ + c = 0) : μ.re < 0 := by
  have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
  simp [pow_two] at hr hi
  by_contra hx; push Not at hx
  have : μ.im * (2 * μ.re + b) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · rw [h0] at hr; nlinarith
  · linarith

lemma cubic_re_neg (μ : ℂ) (a1 a2 a3 : ℝ) (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3)
    (h12 : a3 < a1 * a2) (h : μ ^ 3 + a1 * μ ^ 2 + a2 * μ + a3 = 0) : μ.re < 0 := by
  have hr := congrArg Complex.re h; have hi := congrArg Complex.im h
  simp [pow_succ] at hr hi
  by_contra hx; push Not at hx
  set x := μ.re; set y := μ.im
  have hfac : y * (3 * x ^ 2 - y ^ 2 + 2 * a1 * x + a2) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h0
  · rw [h0] at hr; nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx]
  · have hy : y ^ 2 = 3 * x ^ 2 + 2 * a1 * x + a2 := by linarith
    have : -8 * x ^ 3 - 8 * a1 * x ^ 2 - (2 * a2 + 2 * a1 ^ 2) * x - (a1 * a2 - a3) = 0 := by
      nlinarith
    nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx, mul_nonneg h1.le hx,
      mul_nonneg (mul_nonneg h1.le hx) hx, sq_nonneg a1, mul_nonneg (sq_nonneg a1) hx]

lemma spec1 (a : ℝ) (μ : ℂ) (h : μ ∈ spectrum ℂ ((!![a]).map (algebraMap ℝ ℂ))) : μ = a := by
  rw [mem_spectrum_fin, det_fin_one] at h; simp at h; linear_combination h

lemma spec2 (a b c d : ℝ) (μ : ℂ)
    (h : μ ∈ spectrum ℂ ((!![a, b; c, d]).map (algebraMap ℝ ℂ))) :
    (μ - a) * (μ - d) - b * c = 0 := by
  rw [mem_spectrum_fin, det_fin_two] at h; simpa using h

lemma spec3 (a b c d e f g h' i : ℝ) (μ : ℂ)
    (h : μ ∈ spectrum ℂ ((!![a, b, c; d, e, f; g, h', i]).map (algebraMap ℝ ℂ))) :
    (μ - a) * (μ - e) * (μ - i) - (μ - a) * f * h' - b * d * (μ - i) - b * f * g
      - c * d * h' - c * g * (μ - e) = 0 := by
  rw [mem_spectrum_fin, det_fin_three] at h; simp at h; linear_combination h

theorem sab_prop1a : TotallyHurwitz (-1 + W0) := by
  intro J hJ μ hμ
  rcases J_cases J hJ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [spectrum_principal_eq _ _ ![0] (e1 0) (fun i => by fin_cases i; rfl)] at hμ
    have hm : (-1 + W0).submatrix ![0] ![0] = !![-67/10] := by
      ext i j; fin_cases i; fin_cases j; simp [W0]; norm_num
    rw [hm] at hμ; rw [spec1 _ _ hμ]; simp; norm_num
  · rw [spectrum_principal_eq _ _ ![1] (e1 1) (fun i => by fin_cases i; rfl)] at hμ
    have hm : (-1 + W0).submatrix ![1] ![1] = !![-1/20] := by
      ext i j; fin_cases i; fin_cases j; simp [W0]; norm_num
    rw [hm] at hμ; rw [spec1 _ _ hμ]; simp; norm_num
  · rw [spectrum_principal_eq _ _ ![2] (e1 2) (fun i => by fin_cases i; rfl)] at hμ
    have hm : (-1 + W0).submatrix ![2] ![2] = !![-1/20] := by
      ext i j; fin_cases i; fin_cases j; simp [W0]; norm_num
    rw [hm] at hμ; rw [spec1 _ _ hμ]; simp; norm_num
  · rw [spectrum_principal_eq _ _ ![0, 1] (e2 0 1 (by decide)) (fun i => by fin_cases i <;> rfl)] at hμ
    have hm : (-1 + W0).submatrix ![0, 1] ![0, 1] = !![-67/10, -19/10; 19/5, -1/20] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W0, one_apply] <;> norm_num
    rw [hm] at hμ; have := spec2 _ _ _ _ _ hμ
    exact quad_re_neg μ (27/4) (1511/200) (by norm_num) (by norm_num)
      (by push_cast at this ⊢; linear_combination this)
  · rw [spectrum_principal_eq _ _ ![0, 2] (e2 0 2 (by decide)) (fun i => by fin_cases i <;> rfl)] at hμ
    have hm : (-1 + W0).submatrix ![0, 2] ![0, 2] = !![-67/10, 57/20; 0, -1/20] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W0, one_apply] <;> norm_num
    rw [hm] at hμ; have := spec2 _ _ _ _ _ hμ
    exact quad_re_neg μ (27/4) (67/200) (by norm_num) (by norm_num)
      (by push_cast at this ⊢; linear_combination this)
  · rw [spectrum_principal_eq _ _ ![1, 2] (e2 1 2 (by decide)) (fun i => by fin_cases i <;> rfl)] at hμ
    have hm : (-1 + W0).submatrix ![1, 2] ![1, 2] = !![-1/20, 57/20; -19/5, -1/20] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W0, one_apply] <;> norm_num
    rw [hm] at hμ; have := spec2 _ _ _ _ _ hμ
    exact quad_re_neg μ (1/10) (4333/400) (by norm_num) (by norm_num)
      (by push_cast at this ⊢; linear_combination this)
  · rw [spectrum_principal_eq _ _ ![0, 1, 2] e3 (fun i => by fin_cases i <;> rfl)] at hμ
    have hm : (-1 + W0).submatrix ![0, 1, 2] ![0, 1, 2] =
        !![-67/10, -19/10, 57/20; 19/5, -1/20, 57/20; 0, -19/5, -1/20] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W0, one_apply] <;> norm_num
    rw [hm] at hμ; have := spec3 _ _ _ _ _ _ _ _ _ _ hμ
    exact cubic_re_neg μ (34/5) (7489/400) (456371/4000) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by push_cast at this ⊢; linear_combination this)




theorem exp_lower_bound {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsSolution W d x) (t : ℝ) (ht : 0 ≤ t) (i : Fin n) :
    Real.exp (-t) * x 0 i ≤ x t i := by
  obtain ⟨h0, hd⟩ := hx
  have hdi : ∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt (fun s => Real.exp s * x s i)
      (Real.exp s * max ((W *ᵥ x s + d) i) 0) (Set.Ici 0) s := by
    intro s hs
    have h1 := (hasDerivWithinAt_pi.mp (hd s hs)) i
    have h2 : HasDerivWithinAt (fun y => Real.exp y * x y i)
        (Real.exp s * x s i + Real.exp s * field W d (x s) i) (Set.Ici 0) s :=
      ((Real.hasDerivAt_exp s).hasDerivWithinAt).mul h1
    exact h2.congr_deriv (by simp only [field, relu, Pi.add_apply, Pi.neg_apply]; ring)
  have hmono : MonotoneOn (fun s => Real.exp s * x s i) (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · intro s hs; exact (hdi s hs).continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs ⊢
      exact (hdi s (Set.Ioi_subset_Ici_self hs)).mono Set.Ioi_subset_Ici_self
    · intro s _; exact mul_nonneg (Real.exp_pos s).le (le_max_right _ _)
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [Real.exp_zero, one_mul] at this
  rw [Real.exp_neg]
  rw [inv_mul_le_iff₀ (Real.exp_pos t)]; exact this

theorem nonneg_invariant {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (hx : IsSolution W d x) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ x t := by
  intro i
  exact le_trans (mul_nonneg (Real.exp_pos _).le (hx.1 i)) (exp_lower_bound W d x hx t ht i)




theorem charpoly_full : (-1 + W0).charpoly =
    X ^ 3 + C (34/5 : ℝ) * X ^ 2 + C (7489/400) * X + C (456371/4000) := by
  rw [Matrix.charpoly, det_fin_three]
  apply Polynomial.funext; intro r
  simp [W0, one_apply]
  ring

end Sabau2026

theorem solution : Sabau2026.TotallyHurwitz (-1 + Sabau2026.W0) :=
  Sabau2026.sab_prop1a
