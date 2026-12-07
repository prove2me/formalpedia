-- Prove2me | solution 1 for ClassicalShadow.Linear.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:49:21.466375+00:00
-- url     : https://prove2.me/submissions/56eadcec-e67f-4d8b-a6c6-3682e94868a3

import Mathlib
import Definitions.hex_05.hex_a6.Def_ClassicalShadow_Linear_Setting

open scoped ComplexOrder Matrix

namespace ClassicalShadow.Linear.Lemma1Aux

variable {n : ℕ} {ι : Type} [Fintype ι]

lemma diagEntry_eq (E : Primitive n ι) (i : ι) (X : Op n) (b : Bits n) :
    diagEntry E i X b = diagFunctional E i b X := by
  simp [diagEntry, diagFunctional]

lemma diagEntry_conjTranspose (E : Primitive n ι) (i : ι) (X : Op n) (b : Bits n) :
    diagEntry E i Xᴴ b = star (diagEntry E i X b) := by
  have h : E.mat i * Xᴴ * star (E.mat i) = (E.mat i * X * star (E.mat i))ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  simp only [diagEntry, h, Matrix.conjTranspose_apply]

lemma trace_mul_rotProj (E : Primitive n ι) (i : ι) (Y : Op n) (b : Bits n) :
    (Y * rotProj E i b).trace = diagEntry E i Y b := by
  unfold rotProj diagEntry proj
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_single]
  simp [Matrix.mul_assoc]

lemma measChannel_apply (E : Primitive n ι) (X : Op n) :
    measChannel E X = ∑ i, ∑ b, ((E.w.prob i : ℂ) * diagEntry E i X b) • rotProj E i b := by
  simp [measChannel, LinearMap.sum_apply, diagEntry_eq, mul_smul]

lemma trace_conjTranspose_mul_measChannel (E : Primitive n ι) (X : Op n) :
    (Xᴴ * measChannel E X).trace =
      ∑ i, ∑ b, ((E.w.prob i * Complex.normSq (diagEntry E i X b) : ℝ) : ℂ) := by
  rw [measChannel_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rotProj, diagEntry_conjTranspose,
    smul_eq_mul]
  push_cast
  rw [Complex.star_def, mul_assoc, Complex.mul_conj]

lemma diag_zero_of_measChannel_eq_zero (E : Primitive n ι) (X : Op n)
    (hX : measChannel E X = 0) (i : ι) (hi : 0 < E.w.prob i) (b : Bits n) :
    diagEntry E i X b = 0 := by
  have h := trace_conjTranspose_mul_measChannel E X
  rw [hX, Matrix.mul_zero, Matrix.trace_zero] at h
  have h' : ∑ i, ∑ b, (E.w.prob i * Complex.normSq (diagEntry E i X b)) = 0 := by
    exact_mod_cast h.symm
  have hnn : ∀ i b, 0 ≤ E.w.prob i * Complex.normSq (diagEntry E i X b) :=
    fun i b => mul_nonneg (E.w.nonneg i) (Complex.normSq_nonneg _)
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun b _ => hnn i b)).1 h' i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnn i b)).1 h1 b (Finset.mem_univ _)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hi.ne'
  · exact Complex.normSq_eq_zero.1 h3

lemma exists_pos (E : Primitive n ι) : ∃ i, 0 < E.w.prob i := by
  by_contra h
  push Not at h
  have : ∑ i, E.w.prob i ≤ 0 := Finset.sum_nonpos fun i _ => h i
  rw [E.w.sum_eq_one] at this
  norm_num at this

lemma sum_diagEntry (E : Primitive n ι) (i : ι) (X : Op n) :
    ∑ b, diagEntry E i X b = X.trace := by
  change (E.mat i * X * star (E.mat i)).trace = X.trace
  rw [Matrix.trace_mul_cycle, Primitive.mat]
  simp

lemma one_add_smul_posSemidef (A : Op n) (hA : A.IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ ((1 : Op n) + (t : ℂ) • A).PosSemidef := by
  set s : ℝ := ∑ j, |hA.eigenvalues j|
  have hs : 0 ≤ s := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨1 / (1 + s), by positivity, ?_⟩
  have hspec := hA.spectral_theorem
  have key : (1 : Op n) + (((1 / (1 + s) : ℝ)) : ℂ) • A =
      Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun j => (((1 + (1 / (1 + s)) * hA.eigenvalues j : ℝ)) : ℂ)) := by
    conv_lhs => rw [hspec]
    rw [← map_one (Unitary.conjStarAlgAut ℂ (Op n) hA.eigenvectorUnitary), ← map_smul, ← map_add]
    congr 1
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  rw [key, Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro j
  have hj : |hA.eigenvalues j| ≤ s :=
    Finset.single_le_sum (f := fun j => |hA.eigenvalues j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ j)
  have : 0 ≤ 1 + 1 / (1 + s) * hA.eigenvalues j := by
    have h1 : -(1 + s) ≤ hA.eigenvalues j := by
      have := neg_abs_le (hA.eigenvalues j); linarith
    rw [div_mul_eq_mul_div, one_mul, ← sub_nonneg]
    have : 0 ≤ (hA.eigenvalues j + (1 + s)) / (1 + s) := div_nonneg (by linarith) (by linarith)
    calc (0 : ℝ) ≤ (hA.eigenvalues j + (1 + s)) / (1 + s) := this
      _ = 1 + hA.eigenvalues j / (1 + s) - 0 := by field_simp; ring
  exact_mod_cast this

lemma hermitian_eq_zero (E : Primitive n ι) (hE : TomographicallyComplete E) (A : Op n)
    (hA : A.IsHermitian) (hd : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i A b = 0) : A = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_pos E
  have htr : A.trace = 0 := by
    rw [← sum_diagEntry E i₀]; exact Finset.sum_eq_zero fun b _ => hd i₀ hi₀ b
  obtain ⟨t, ht, hpsd⟩ := one_add_smul_posSemidef A hA
  set D : ℂ := (Fintype.card (Bits n) : ℂ)
  have hDpos : (0 : ℝ) < Fintype.card (Bits n) := by exact_mod_cast Fintype.card_pos
  have hD : D ≠ 0 := by
    simp only [D]; exact_mod_cast hDpos.ne'
  have hDinv : (0 : ℂ) ≤ D⁻¹ := by
    simp only [D]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact_mod_cast (inv_pos.2 hDpos).le
  let ρ : Op n := D⁻¹ • (1 : Op n)
  let σ : Op n := D⁻¹ • ((1 : Op n) + (t : ℂ) • A)
  have hρ : WildeQIT.IsDensityOperator ρ := by
    refine ⟨Matrix.PosSemidef.one.smul hDinv, ?_⟩
    simp [ρ, Matrix.trace_one, D]
  have hσ : WildeQIT.IsDensityOperator σ := by
    refine ⟨hpsd.smul hDinv, ?_⟩
    simp [σ, Matrix.trace_add, Matrix.trace_one, htr, D]
  have hσρ : σ = ρ := by
    by_contra hne
    obtain ⟨i, hi, b, hb⟩ := hE σ ρ hσ hρ hne
    apply hb
    show diagEntry E i (D⁻¹ • (1 + (t : ℂ) • A)) b = diagEntry E i (D⁻¹ • 1) b
    rw [diagEntry_eq, diagEntry_eq, map_smul, map_smul, map_add, map_smul, ← diagEntry_eq E i A,
      hd i hi b, smul_zero, add_zero]
  have h2 : (D⁻¹ * (t : ℂ)) • A = 0 := by
    have : σ - ρ = (D⁻¹ * (t : ℂ)) • A := by
      simp only [σ, ρ, smul_add, mul_smul]; abel
    rw [← this, hσρ, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · exfalso
    rcases mul_eq_zero.1 h with h | h
    · exact inv_ne_zero hD h
    · exact ht.ne' (by exact_mod_cast h)
  · exact h


theorem measChannel_isUnit' (E : Primitive n ι)
    (hE : TomographicallyComplete E) : IsUnit (measChannel E) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro X hX
  have hd := diag_zero_of_measChannel_eq_zero E X hX
  have hdH : ∀ i, 0 < E.w.prob i → ∀ b, diagEntry E i Xᴴ b = 0 := by
    intro i hi b; rw [diagEntry_conjTranspose, hd i hi b, star_zero]
  have hA : X + Xᴴ = 0 := by
    apply hermitian_eq_zero E hE
    · simp [Matrix.IsHermitian, Matrix.conjTranspose_add, add_comm]
    · intro i hi b
      rw [diagEntry_eq, map_add, ← diagEntry_eq, ← diagEntry_eq, hd i hi b, hdH i hi b, add_zero]
  have hB : Complex.I • (X - Xᴴ) = 0 := by
    apply hermitian_eq_zero E hE
    · simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I]
      rw [neg_smul, ← smul_neg, neg_sub]
    · intro i hi b
      rw [diagEntry_eq, map_smul, map_sub, ← diagEntry_eq, ← diagEntry_eq, hd i hi b,
        hdH i hi b, sub_zero, smul_zero]
  have hB' : X - Xᴴ = 0 := (smul_eq_zero.1 hB).resolve_left Complex.I_ne_zero
  have : (2 : ℂ) • X = 0 := by
    rw [two_smul]
    calc X + X = (X + Xᴴ) + (X - Xᴴ) := by abel
      _ = 0 := by rw [hA, hB', add_zero]
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

lemma trace_rotProj (E : Primitive n ι) (i : ι) (b : Bits n) : (rotProj E i b).trace = 1 := by
  have h := trace_mul_rotProj E i 1 b
  rw [Matrix.one_mul] at h
  rw [h, diagEntry, Matrix.mul_one, Primitive.mat,
    (Matrix.mem_unitaryGroup_iff).1 (E.U i).2, Matrix.one_apply_eq]

lemma trace_measChannel (E : Primitive n ι) (X : Op n) : (measChannel E X).trace = X.trace := by
  rw [measChannel_apply, Matrix.trace_sum]
  simp_rw [Matrix.trace_sum, Matrix.trace_smul, trace_rotProj, smul_eq_mul, mul_one,
    ← Finset.mul_sum, sum_diagEntry, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, E.w.sum_eq_one, Complex.ofReal_one, one_mul]

lemma measChannel_inv_apply (E : Primitive n ι) (hE : TomographicallyComplete E) (Y : Op n) :
    measChannel E (measChannelInv E Y) = Y := by
  have h := Ring.mul_inverse_cancel _ (measChannel_isUnit' (n := n) (ι := ι) E hE)
  exact LinearMap.congr_fun h Y

lemma inv_measChannel_apply (E : Primitive n ι) (hE : TomographicallyComplete E) (Y : Op n) :
    measChannelInv E (measChannel E Y) = Y := by
  have h := Ring.inverse_mul_cancel _ (measChannel_isUnit' (n := n) (ι := ι) E hE)
  exact LinearMap.congr_fun h Y

lemma diagEntry_real (E : Primitive n ι) (i : ι) (ρ : Op n) (hρ : ρ.IsHermitian) (b : Bits n) :
    ((diagEntry E i ρ b).re : ℂ) = diagEntry E i ρ b := by
  have h := diagEntry_conjTranspose E i ρ b
  rw [hρ.eq] at h
  exact Complex.conj_eq_iff_re.1 h.symm


lemma trace_mul_measChannel (E : Primitive n ι) (X Y : Op n) :
    (X * measChannel E Y).trace =
      ∑ i, ∑ b, (E.w.prob i : ℂ) * (diagEntry E i Y b * diagEntry E i X b) := by
  rw [measChannel_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_rotProj, smul_eq_mul, mul_assoc]

lemma trace_mul_measChannel_comm (E : Primitive n ι) (X Y : Op n) :
    (X * measChannel E Y).trace = (Y * measChannel E X).trace := by
  rw [trace_mul_measChannel, trace_mul_measChannel]
  simp only [mul_comm (diagEntry E _ Y _)]

lemma selfAdjoint (E : Primitive n ι) (hE : TomographicallyComplete E) (X Y : Op n) :
    (X * measChannelInv E Y).trace = (measChannelInv E X * Y).trace := by
  conv_lhs => rw [← measChannel_inv_apply E hE X]
  rw [Matrix.trace_mul_comm, ← trace_mul_measChannel_comm, measChannel_inv_apply E hE Y]

lemma rotProj_conjTranspose (E : Primitive n ι) (i : ι) (b : Bits n) :
    (rotProj E i b)ᴴ = rotProj E i b := by
  simp [rotProj, proj, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

lemma measChannel_conjTranspose (E : Primitive n ι) (X : Op n) :
    measChannel E Xᴴ = (measChannel E X)ᴴ := by
  rw [measChannel_apply, measChannel_apply, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_smul, rotProj_conjTranspose, diagEntry_conjTranspose]
  simp

lemma measChannelInv_hermitian (E : Primitive n ι) (hE : TomographicallyComplete E) (X : Op n)
    (hX : X.IsHermitian) : (measChannelInv E X).IsHermitian := by
  have h : measChannel E (measChannelInv E X)ᴴ = measChannel E (measChannelInv E X) := by
    rw [measChannel_conjTranspose, measChannel_inv_apply E hE, hX.eq]
  have h2 := congrArg (measChannelInv E) h
  rw [inv_measChannel_apply E hE, inv_measChannel_apply E hE] at h2
  exact h2

lemma traceless_hermitian (O : Op n) (hO : O.IsHermitian) : (traceless O).IsHermitian := by
  unfold traceless
  have hc : star (O.trace / (2 : ℂ) ^ n) = O.trace / (2 : ℂ) ^ n := by
    rw [star_div₀, ← Matrix.trace_conjTranspose, hO.eq]; simp
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hc,
    Matrix.conjTranspose_one, hO.eq]

lemma snapEstimate_split (E : Primitive n ι) (hE : TomographicallyComplete E) (O : Op n)
    (ω : ι × Bits n) :
    snapEstimate E O ω = snapEstimate E (traceless O) ω + (O.trace / (2 : ℂ) ^ n).re := by
  have htr : (shadow E ω).trace = 1 := by
    rw [shadow, ← trace_measChannel E, measChannel_inv_apply E hE, trace_rotProj]
  unfold snapEstimate traceless
  rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htr,
    smul_eq_mul, mul_one, Complex.sub_re]
  ring

lemma snapEstimate_eq (E : Primitive n ι) (hE : TomographicallyComplete E) (X : Op n)
    (i : ι) (b : Bits n) :
    snapEstimate E X (i, b) = (diagEntry E i (measChannelInv E X) b).re := by
  rw [snapEstimate, shadow, selfAdjoint E hE, trace_mul_rotProj]

lemma diagEntry_re_nonneg (E : Primitive n ι) (i : ι) (σ : Op n)
    (hσ : WildeQIT.IsDensityOperator σ) (b : Bits n) : 0 ≤ (diagEntry E i σ b).re := by
  have h : (E.mat i * σ * star (E.mat i)).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]; exact hσ.1.mul_mul_conjTranspose_same _
  have := h.diag_nonneg (i := b)
  exact (Complex.nonneg_iff.1 this).1

lemma diagEntry_re_le_one (E : Primitive n ι) (i : ι) (σ : Op n)
    (hσ : WildeQIT.IsDensityOperator σ) (b : Bits n) : (diagEntry E i σ b).re ≤ 1 := by
  have hs : ∑ b, (diagEntry E i σ b).re = 1 := by
    rw [← Complex.re_sum, sum_diagEntry, hσ.2, Complex.one_re]
  rw [← hs]
  exact Finset.single_le_sum (f := fun b => (diagEntry E i σ b).re)
    (fun b _ => diagEntry_re_nonneg E i σ hσ b) (Finset.mem_univ b)

lemma sum_snapProb (E : Primitive n ι) (ρ : Op n) (hρ : WildeQIT.IsDensityOperator ρ) :
    ∑ ω, snapProb E ρ ω = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [snapProb, ← Finset.mul_sum, ← Complex.re_sum, sum_diagEntry, hρ.2, Complex.one_re,
    mul_one, E.w.sum_eq_one]

lemma var_le (p o : ι × Bits n → ℝ) (hp : ∑ ω, p ω = 1) (a : ℝ) :
    ∑ ω, p ω * (o ω - ∑ ω', p ω' * o ω') ^ 2 ≤ ∑ ω, p ω * (o ω - a) ^ 2 := by
  set m := ∑ ω', p ω' * o ω'
  have key : ∑ ω, p ω * (o ω - a) ^ 2 =
      ∑ ω, p ω * (o ω - m) ^ 2 + (m - a) ^ 2 := by
    have : ∀ ω, p ω * (o ω - a) ^ 2 =
        p ω * (o ω - m) ^ 2 + (2 * (m - a)) * (p ω * o ω) - (2 * (m - a) * m - (m - a) ^ 2) * p ω := by
      intro ω; ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp]
    ring
  rw [key]; nlinarith [sq_nonneg (m - a)]

end ClassicalShadow.Linear.Lemma1Aux

open ClassicalShadow.Linear ClassicalShadow.Linear.Lemma1Aux in
theorem solution {n : ℕ} {ι : Type} [Fintype ι] (E : Primitive n ι)
    (hE : TomographicallyComplete E) (ρ : Op n) (hρ : WildeQIT.IsDensityOperator ρ)
    (O : Op n) (hO : O.IsHermitian) :
    snapVar E ρ O ≤ shadowNorm E (traceless O) ^ 2 := by
  set Y := measChannelInv E (traceless O)
  have hY : Y.IsHermitian := measChannelInv_hermitian E hE _ (traceless_hermitian O hO)
  set f : {σ : Op n // WildeQIT.IsDensityOperator σ} → ℝ := fun σ =>
    ∑ i, E.w.prob i * ∑ b, (diagEntry E i σ.1 b).re * ((diagEntry E i Y b) ^ 2).re
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨∑ i, E.w.prob i * ∑ b, |((diagEntry E i Y b) ^ 2).re|, ?_⟩
    rintro _ ⟨σ, rfl⟩
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun b _ => ?_) (E.w.nonneg i)
    have h0 := diagEntry_re_nonneg E i σ.1 σ.2 b
    have h1 := diagEntry_re_le_one E i σ.1 σ.2 b
    calc (diagEntry E i σ.1 b).re * ((diagEntry E i Y b) ^ 2).re
        ≤ (diagEntry E i σ.1 b).re * |((diagEntry E i Y b) ^ 2).re| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) h0
      _ ≤ 1 * |((diagEntry E i Y b) ^ 2).re| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = _ := one_mul _
  have hstep : snapVar E ρ O ≤ f ⟨ρ, hρ⟩ := by
    unfold snapVar snapMean
    refine (var_le _ _ (sum_snapProb E ρ hρ) (O.trace / (2 : ℂ) ^ n).re).trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hreal := diagEntry_real E i Y hY b
    have hsq : ((diagEntry E i Y b) ^ 2).re = (diagEntry E i Y b).re ^ 2 := by
      have hIm : (diagEntry E i Y b).im = 0 := by rw [← hreal, Complex.ofReal_im]
      simp [sq, Complex.mul_re, hIm]
    rw [snapEstimate_split E hE, add_sub_cancel_right, snapEstimate_eq E hE, snapProb, hsq]
    ring
  have hle : f ⟨ρ, hρ⟩ ≤ ⨆ σ, f σ := le_ciSup hbdd _
  have hnn : 0 ≤ snapVar E ρ O := by
    unfold snapVar
    refine Finset.sum_nonneg fun ω _ => mul_nonneg ?_ (sq_nonneg _)
    exact mul_nonneg (E.w.nonneg _) (diagEntry_re_nonneg E _ ρ hρ _)
  unfold shadowNorm
  rw [Real.sq_sqrt (by linarith)]
  exact hstep.trans hle
