-- Prove2me | solution 1 for LindbladTolerant.Testing.TN.hermitian_trace_norm_toolkit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:19:21.276303+00:00
-- url     : https://prove2.me/submissions/ec998498-ac86-418c-a284-842579ae3288

import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model

set_option autoImplicit false
open scoped ComplexOrder Matrix BigOperators

namespace LindbladTolerant.Testing.TNCPtn
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def EU {X : Matrix ι ι ℂ} (hX : X.IsHermitian) : Matrix ι ι ℂ := hX.eigenvectorUnitary

lemma EU_star_mul {X : Matrix ι ι ℂ} (hX : X.IsHermitian) : star (EU hX) * EU hX = 1 := by
  unfold EU; exact Unitary.coe_star_mul_self _

lemma EU_mul_star {X : Matrix ι ι ℂ} (hX : X.IsHermitian) : EU hX * star (EU hX) = 1 := by
  unfold EU; exact Unitary.coe_mul_star_self _

lemma spec (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X = EU hX * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star (EU hX) := by
  conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rfl

lemma trace_cfc (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace = ∑ i, ((f (hX.eigenvalues i) : ℝ) : ℂ) := by
  rw [hX.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  simp

lemma trace_mul_spec (X A : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (A * X).trace = ∑ i, (star (EU hX) * A * EU hX) i i * ((hX.eigenvalues i : ℝ) : ℂ) := by
  conv_lhs => rw [spec X hX]
  rw [show A * (EU hX * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * star (EU hX)) =
      (A * EU hX * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * star (EU hX) by
        simp only [Matrix.mul_assoc], trace_mul_comm,
    show star (EU hX) * (A * EU hX * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) =
      (star (EU hX) * A * EU hX) * diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) by
        simp only [Matrix.mul_assoc]]
  simp [trace, mul_diagonal]

noncomputable def w {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (A : Matrix ι ι ℂ) (i : ι) : ℝ :=
  ((star (EU hX) * A * EU hX) i i).re

lemma re_trace_mul_spec (X A : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    (A * X).trace.re = ∑ i, w hX A i * hX.eigenvalues i := by
  rw [trace_mul_spec X A hX, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [w, Complex.mul_re]

lemma w_nonneg {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) :
    0 ≤ w hX A i := by
  have hB : (star (EU hX) * A * EU hX).PosSemidef := by
    simpa [star_eq_conjTranspose] using hA.conjTranspose_mul_mul_same (EU hX)
  exact (Complex.nonneg_iff.1 (hB.diag_nonneg (i := i))).1

lemma w_sub {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (A B : Matrix ι ι ℂ) (i : ι) :
    w hX (A - B) i = w hX A i - w hX B i := by
  simp [w, Matrix.mul_sub, Matrix.sub_mul]

lemma w_one {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (i : ι) : w hX 1 i = 1 := by
  simp [w, EU_star_mul]

lemma w_sum {X : Matrix ι ι ℂ} (hX : X.IsHermitian) {κ : Type} (s : Finset κ) (E : κ → Matrix ι ι ℂ) (i : ι) :
    w hX (∑ a ∈ s, E a) i = ∑ a ∈ s, w hX (E a) i := by
  simp [w, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Complex.re_sum]

lemma wsum_real (a b l : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i + b i ≤ 1) :
    |∑ i, a i * l i - ∑ i, b i * l i| ≤ ∑ i, |l i| := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  have : |a i - b i| ≤ 1 := abs_le.2 ⟨by linarith [ha i, hb i, hab i], by linarith [ha i, hb i, hab i]⟩
  exact mul_le_of_le_one_left (abs_nonneg _) this

lemma whalf_real (a l : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hl : ∑ i, l i = 0) :
    |∑ i, a i * l i| ≤ (∑ i, |l i|) / 2 := by
  have up : ∀ i, a i * l i ≤ (|l i| + l i) / 2 := by
    intro i; rcases le_total 0 (l i) with h | h
    · rw [abs_of_nonneg h]; nlinarith [ha i, ha1 i]
    · rw [abs_of_nonpos h]; nlinarith [ha i, ha1 i]
  have lo : ∀ i, (l i - |l i|) / 2 ≤ a i * l i := by
    intro i; rcases le_total 0 (l i) with h | h
    · rw [abs_of_nonneg h]; nlinarith [ha i, ha1 i]
    · rw [abs_of_nonpos h]; nlinarith [ha i, ha1 i]
  have s1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => up i)
  have s2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => lo i)
  rw [← Finset.sum_div, Finset.sum_add_distrib, hl] at s1
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hl] at s2
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma tn_herm (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    QAlgorithms.traceNorm X = ∑ i, |hX.eigenvalues i| := by
  unfold QAlgorithms.traceNorm
  have h2 : Xᴴ * X = X ^ 2 := by rw [hX.eq, sq]
  rw [h2, ← cfc_comp_pow (R := ℝ) Real.sqrt 2 X (Real.continuous_sqrt.continuousOn)
    (show IsSelfAdjoint X from hX), trace_cfc X hX, Complex.re_sum]
  simp [Real.sqrt_sq_eq_abs]

lemma tn_psd (X : Matrix ι ι ℂ) (hX : X.PosSemidef) : QAlgorithms.traceNorm X = X.trace.re := by
  rw [tn_herm X hX.1, hX.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_of_nonneg (hX.eigenvalues_nonneg i)]; simp

lemma G (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (A B : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : (1 - A - B).PosSemidef) :
    |(A * X).trace.re - (B * X).trace.re| ≤ QAlgorithms.traceNorm X := by
  rw [tn_herm X hX, re_trace_mul_spec X A hX, re_trace_mul_spec X B hX]
  refine wsum_real _ _ _ (w_nonneg hX hA) (w_nonneg hX hB) (fun i => ?_)
  have := w_nonneg hX hAB i
  rw [w_sub, w_sub, w_one] at this
  linarith

lemma posproj (Z : Matrix ι ι ℂ) (hZ : Z.IsHermitian) :
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧ (1 - P).PosSemidef ∧
      QAlgorithms.traceNorm Z = (P * Z).trace.re - ((1 - P) * Z).trace.re := by
  set U := EU hZ
  let e : ι → ℂ := fun i => if 0 ≤ hZ.eigenvalues i then 1 else 0
  let e' : ι → ℂ := fun i => if 0 ≤ hZ.eigenvalues i then 0 else 1
  have hd : (diagonal e).PosSemidef := posSemidef_diagonal_iff.2 (fun i => by
    simp only [e]; split_ifs <;> simp)
  have hd' : (diagonal e').PosSemidef := posSemidef_diagonal_iff.2 (fun i => by
    simp only [e']; split_ifs <;> simp)
  have hP : (U * diagonal e * star U).PosSemidef := by
    simpa [star_eq_conjTranspose] using hd.mul_mul_conjTranspose_same U
  have hP'0 : (U * diagonal e' * star U).PosSemidef := by
    simpa [star_eq_conjTranspose] using hd'.mul_mul_conjTranspose_same U
  have he : diagonal e' = 1 - diagonal e := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [e, e', diagonal_apply_eq, Matrix.sub_apply, one_apply_eq]; split_ifs <;> simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  have h1P : U * diagonal e' * star U = 1 - U * diagonal e * star U := by
    rw [he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, EU_mul_star]
  refine ⟨U * diagonal e * star U, hP, h1P ▸ hP'0, ?_⟩
  rw [tn_herm Z hZ, re_trace_mul_spec Z _ hZ, re_trace_mul_spec Z _ hZ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hw : ∀ d : ι → ℂ, w hZ (U * diagonal d * star U) i = (d i).re := by
    intro d
    simp only [w]
    rw [show star (EU hZ) * (U * diagonal d * star U) * EU hZ =
        (star U * U) * diagonal d * (star U * U) by simp only [U, Matrix.mul_assoc],
      EU_star_mul, Matrix.one_mul, Matrix.mul_one, diagonal_apply_eq]
  rw [← h1P, hw, hw]
  simp only [e, e']
  rcases le_or_gt 0 (hZ.eigenvalues i) with h | h
  · rw [if_pos h, if_pos h, abs_of_nonneg h]; simp
  · rw [if_neg (not_le.2 h), if_neg (not_le.2 h), abs_of_neg h]; simp

lemma tn_gen (M : Matrix ι ι ℂ) :
    QAlgorithms.traceNorm M = ∑ i, Real.sqrt ((posSemidef_conjTranspose_mul_self M).1.eigenvalues i) := by
  unfold QAlgorithms.traceNorm
  rw [trace_cfc _ (posSemidef_conjTranspose_mul_self M).1, Complex.re_sum]
  simp

lemma F_eq (M : Matrix ι ι ℂ) :
    ∑ i, (posSemidef_conjTranspose_mul_self M).1.eigenvalues i = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have h : (Mᴴ * M).trace.re = ∑ i, (posSemidef_conjTranspose_mul_self M).1.eigenvalues i := by
    rw [(posSemidef_conjTranspose_mul_self M).1.trace_eq_sum_eigenvalues, Complex.re_sum]
    simp
  rw [← h, Finset.sum_comm]
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [conjTranspose_apply, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma sq_le_sq_sum (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) : ∑ i, a i ^ 2 ≤ (∑ i, a i) ^ 2 := by
  rw [sq (∑ i, a i), Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)) (ha i)

lemma tn_bounds (M : Matrix ι ι ℂ) :
    0 ≤ QAlgorithms.traceNorm M ∧
    (∑ i, ∑ j, ‖M i j‖ ^ 2) ≤ QAlgorithms.traceNorm M ^ 2 ∧
    QAlgorithms.traceNorm M ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hN := posSemidef_conjTranspose_mul_self M
  have hμ : ∀ i, 0 ≤ hN.1.eigenvalues i := hN.eigenvalues_nonneg
  have hs : ∀ i, Real.sqrt (hN.1.eigenvalues i) ^ 2 = hN.1.eigenvalues i := fun i => Real.sq_sqrt (hμ i)
  rw [tn_gen M, ← F_eq M]
  refine ⟨Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _), ?_, ?_⟩
  · have := sq_le_sq_sum (fun i => Real.sqrt (hN.1.eigenvalues i)) (fun i => Real.sqrt_nonneg _)
    simp only [hs] at this
    exact this
  · have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => Real.sqrt (hN.1.eigenvalues i))
    simp only [hs, Finset.card_univ] at this
    exact this

lemma entry_le (M : Matrix ι ι ℂ) (i j : ι) : ‖M i j‖ ≤ Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h1 : ‖M i j‖ ^ 2 ≤ ∑ j', ‖M i j'‖ ^ 2 :=
    Finset.single_le_sum (f := fun j' => ‖M i j'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', ‖M i j'‖ ^ 2 ≤ ∑ i', ∑ j', ‖M i' j'‖ ^ 2 :=
    Finset.single_le_sum (f := fun i' => ∑ j', ‖M i' j'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
  linarith

lemma tensorId_entry_le (g : Super ι ι) (x : Op (ι × ι)) (i j : ι × ι) :
    ‖tensorId g x i j‖ ≤ (∑ p, ∑ q, ‖g p q‖) * Real.sqrt (∑ i, ∑ j, ‖x i j‖ ^ 2) := by
  set S := Real.sqrt (∑ i, ∑ j, ‖x i j‖ ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  unfold tensorId
  calc ‖∑ r, ∑ s, g (i.1, j.1) (r, s) * x (r, i.2) (s, j.2)‖
      ≤ ∑ r, ∑ s, ‖g (i.1, j.1) (r, s)‖ * S := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (entry_le x _ _) (norm_nonneg _)
    _ = (∑ q, ‖g (i.1, j.1) q‖) * S := by
        rw [Finset.sum_mul, Fintype.sum_prod_type]
    _ ≤ (∑ p, ∑ q, ‖g p q‖) * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        exact Finset.single_le_sum (f := fun p => ∑ q, ‖g p q‖)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ _)

lemma tensorId_bound (g : Super ι ι) :
    ∃ C : ℝ, ∀ x : Op (ι × ι), QAlgorithms.traceNorm (tensorId g x) ≤ C * QAlgorithms.traceNorm x := by
  set G := ∑ p, ∑ q, ‖g p q‖
  set d := (Fintype.card (ι × ι) : ℝ)
  refine ⟨Real.sqrt (d * d ^ 2 * G ^ 2), fun x => ?_⟩
  obtain ⟨h0, h1, h2⟩ := tn_bounds (tensorId g x)
  obtain ⟨k0, k1, k2⟩ := tn_bounds x
  set Fx := ∑ i, ∑ j, ‖x i j‖ ^ 2
  have hFx : 0 ≤ Fx := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have he : ∀ i j, ‖tensorId g x i j‖ ^ 2 ≤ G ^ 2 * Fx := by
    intro i j
    have := tensorId_entry_le g x i j
    have h := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [mul_pow, Real.sq_sqrt hFx] at h
    exact h
  have hF : (∑ i, ∑ j, ‖tensorId g x i j‖ ^ 2) ≤ d ^ 2 * (G ^ 2 * Fx) := by
    calc (∑ i, ∑ j, ‖tensorId g x i j‖ ^ 2) ≤ ∑ _i : ι × ι, ∑ _j : ι × ι, G ^ 2 * Fx :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
      _ = d ^ 2 * (G ^ 2 * Fx) := by simp [d]; ring
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have key : QAlgorithms.traceNorm (tensorId g x) ^ 2 ≤
      (d * d ^ 2 * G ^ 2) * QAlgorithms.traceNorm x ^ 2 := by
    calc _ ≤ d * (d ^ 2 * (G ^ 2 * Fx)) := h2.trans (mul_le_mul_of_nonneg_left hF hd)
      _ ≤ d * (d ^ 2 * (G ^ 2 * QAlgorithms.traceNorm x ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hd
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left k1 (by positivity)
      _ = _ := by ring
  have := Real.sqrt_le_sqrt key
  rw [Real.sqrt_sq h0, Real.sqrt_mul (by positivity), Real.sqrt_sq k0] at this
  exact this

lemma tn_pos (x : Matrix ι ι ℂ) (hx : x ≠ 0) : 0 < QAlgorithms.traceNorm x := by
  obtain ⟨h0, h1, _⟩ := tn_bounds x
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; apply hx
    rw [← h] at h1
    have hz : ∑ i, ∑ j, ‖x i j‖ ^ 2 = 0 :=
      le_antisymm (by simpa using h1) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    ext i j
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))).1 hz i
      (Finset.mem_univ _)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 h3 j (Finset.mem_univ _)
    simpa using h4

lemma tn_zero : QAlgorithms.traceNorm (0 : Matrix ι ι ℂ) = 0 := by
  obtain ⟨h0, _, h2⟩ := tn_bounds (0 : Matrix ι ι ℂ)
  simp at h2
  nlinarith

end LindbladTolerant.Testing.TNCPtn

open LindbladTolerant.Testing LindbladTolerant.Testing.TNCPtn Matrix in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] :
    (∀ (X : Matrix ι ι ℂ) (hX : X.IsHermitian),
      QAlgorithms.traceNorm X = ∑ i, |hX.eigenvalues i|) ∧
    (∀ X : Matrix ι ι ℂ, X.PosSemidef → QAlgorithms.traceNorm X = X.trace.re) ∧
    (∀ X Y : Matrix ι ι ℂ, X.IsHermitian → Y.IsHermitian →
      QAlgorithms.traceNorm (X + Y) ≤ QAlgorithms.traceNorm X + QAlgorithms.traceNorm Y) ∧
    (∀ (c : ℝ) (X : Matrix ι ι ℂ), QAlgorithms.traceNorm ((c : ℂ) • X) = |c| * QAlgorithms.traceNorm X) ∧
    (∀ X : Matrix ι ι ℂ, X.IsHermitian → |X.trace.re| ≤ QAlgorithms.traceNorm X) ∧
    (∀ X A : Matrix ι ι ℂ, X.IsHermitian → A.PosSemidef → (1 - A).PosSemidef →
      |(A * X).trace.re| ≤ QAlgorithms.traceNorm X ∧
      (X.trace = 0 → |(A * X).trace.re| ≤ QAlgorithms.traceNorm X / 2)) ∧
    (∀ X P : Matrix ι ι ℂ, X.IsHermitian → P.IsHermitian → P * P = P →
      QAlgorithms.traceNorm (P * X * P) ≤ QAlgorithms.traceNorm X) ∧
    (∀ {κ : Type} [Fintype κ] (E : κ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ),
      (∀ a, (E a).PosSemidef) → ∑ a, E a = 1 → X.IsHermitian →
      ∑ a, |(E a * X).trace.re| ≤ QAlgorithms.traceNorm X) ∧
    (∀ (g : Super ι ι) (Y : Op (ι × ι)), Y.IsHermitian →
      QAlgorithms.traceNorm (tensorId g Y) ≤ diamond g * QAlgorithms.traceNorm Y) := by
  refine ⟨fun X hX => tn_herm X hX, fun X hX => tn_psd X hX, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y hX hY
    obtain ⟨P, hP, hP', h⟩ := posproj (X + Y) (hX.add hY)
    have g1 := G X hX P (1 - P) hP hP' (by rw [sub_self]; exact PosSemidef.zero)
    have g2 := G Y hY P (1 - P) hP hP' (by rw [sub_self]; exact PosSemidef.zero)
    rw [h, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, Complex.add_re, Complex.add_re]
    linarith [le_abs_self ((P * X).trace.re - ((1 - P) * X).trace.re),
      le_abs_self ((P * Y).trace.re - ((1 - P) * Y).trace.re)]
  · intro c X
    unfold QAlgorithms.traceNorm
    have hN : IsSelfAdjoint (Xᴴ * X) := (posSemidef_conjTranspose_mul_self X).1
    have e : ((c : ℂ) • X)ᴴ * ((c : ℂ) • X) = (c ^ 2 : ℝ) • (Xᴴ * X) := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.coe_smul]
      congr 1
      simp [sq]
    have hfun : (fun x : ℝ => Real.sqrt ((c ^ 2 : ℝ) • x)) = fun x => |c| * Real.sqrt x := by
      funext x; rw [smul_eq_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rw [e, ← cfc_comp_smul (c ^ 2 : ℝ) Real.sqrt (Xᴴ * X) (Real.continuous_sqrt.continuousOn) hN]
    simp only [hfun]
    rw [cfc_const_mul |c| Real.sqrt (Xᴴ * X) (Real.continuous_sqrt.continuousOn), trace_smul,
      Complex.smul_re]
    rfl
  · intro X hX
    rw [tn_herm X hX, hX.trace_eq_sum_eigenvalues, Complex.re_sum]
    try simp only [Complex.ofReal_re]
    exact Finset.abs_sum_le_sum_abs _ _
  · intro X A hX hA hA'
    constructor
    · have := G X hX A 0 hA PosSemidef.zero (by rw [sub_zero]; exact hA')
      simpa using this
    · intro h0
      rw [re_trace_mul_spec X A hX, tn_herm X hX]
      refine whalf_real _ _ (w_nonneg hX hA) (fun i => ?_) ?_
      · have := w_nonneg hX hA' i
        rw [w_sub, w_one] at this
        linarith
      · have h := congrArg Complex.re hX.trace_eq_sum_eigenvalues
        rw [h0, Complex.re_sum] at h
        simpa using h.symm
  · intro X P hX hP hPP
    have hW : (P * X * P).IsHermitian := by
      unfold IsHermitian
      rw [conjTranspose_mul, conjTranspose_mul, hP.eq, hX.eq, Matrix.mul_assoc]
    obtain ⟨Q, hQ, hQ', h⟩ := posproj (P * X * P) hW
    have cyc : ∀ R : Matrix ι ι ℂ, (R * (P * X * P)).trace = ((P * R * P) * X).trace := by
      intro R
      rw [show R * (P * X * P) = (R * P * X) * P by simp only [Matrix.mul_assoc], trace_mul_comm,
        show P * (R * P * X) = (P * R * P) * X by simp only [Matrix.mul_assoc]]
    have h1P : (1 - P).PosSemidef := by
      have hsq : (1 - P)ᴴ * (1 - P) = 1 - P := by
        rw [conjTranspose_sub, conjTranspose_one, hP.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP]
        simp
      have := posSemidef_conjTranspose_mul_self (1 - P)
      rwa [hsq] at this
    have hA : (P * Q * P).PosSemidef := by
      have := hQ.conjTranspose_mul_mul_same P
      rwa [hP.eq] at this
    have hB : (P * (1 - Q) * P).PosSemidef := by
      have := hQ'.conjTranspose_mul_mul_same P
      rwa [hP.eq] at this
    have hAB : (1 - P * Q * P - P * (1 - Q) * P) = 1 - P := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPP]; abel
    have g := G X hX (P * Q * P) (P * (1 - Q) * P) hA hB (by rw [hAB]; exact h1P)
    rw [h, cyc, cyc]
    linarith [le_abs_self ((P * Q * P * X).trace.re - (P * (1 - Q) * P * X).trace.re)]
  · intro κ _ E X hE hsum hX
    rw [tn_herm X hX]
    calc ∑ a, |(E a * X).trace.re| ≤ ∑ a, ∑ i, w hX (E a) i * |hX.eigenvalues i| := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [re_trace_mul_spec X (E a) hX]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_nonneg (w_nonneg hX (hE a) i)]
      _ = ∑ i, (∑ a, w hX (E a) i) * |hX.eigenvalues i| := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ = ∑ i, |hX.eigenvalues i| := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← w_sum, hsum, w_one, one_mul]
  · intro g Y _
    by_cases hY : Y = 0
    · subst hY
      have : tensorId g (0 : Op (ι × ι)) = 0 := by funext i j; simp [tensorId]
      rw [this, tn_zero]; simp
    · obtain ⟨C, hC⟩ := tensorId_bound g
      have hpos := tn_pos Y hY
      have hbdd : BddAbove {r : ℝ | ∃ x : Op (ι × ι), x ≠ 0 ∧
          r = QAlgorithms.traceNorm (tensorId g x) / QAlgorithms.traceNorm x} := by
        refine ⟨C, fun r ⟨x, hx, hr⟩ => ?_⟩
        rw [hr, div_le_iff₀ (tn_pos x hx)]
        exact hC x
      have hle := le_csSup hbdd ⟨Y, hY, rfl⟩
      unfold diamond
      calc QAlgorithms.traceNorm (tensorId g Y)
          = (QAlgorithms.traceNorm (tensorId g Y) / QAlgorithms.traceNorm Y) * QAlgorithms.traceNorm Y := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hle hpos.le
