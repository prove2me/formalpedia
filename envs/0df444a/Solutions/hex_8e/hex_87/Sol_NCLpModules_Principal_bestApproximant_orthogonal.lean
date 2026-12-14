-- Prove2me | solution 1 for NCLpModules.Principal.bestApproximant_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:04:21.646683+00:00
-- url     : https://prove2.me/submissions/f14e5409-a83f-417b-8d05-c8d8f1d0e05d

import Mathlib
import Definitions.hex_e6.hex_bb.Def_NCLpModules_Principal_Model

open scoped Matrix ComplexOrder
open NCLpModules.Principal

namespace P2M_8e87ead8

lemma trace_cfc_re {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (f : ℝ → ℝ) :
    (cfc f X).trace.re = ∑ i, f (hX.eigenvalues i) := by
  rw [hX.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  simp

lemma sqrt_mul_sqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    cfc Real.sqrt A * cfc Real.sqrt A = A := by
  have hsa : IsSelfAdjoint A := hA.isHermitian
  rw [← cfc_mul Real.sqrt Real.sqrt A]
  conv_rhs => rw [← cfc_id' ℝ A]
  apply cfc_congr
  intro x hx
  have : 0 ≤ x := by
    obtain ⟨i, rfl⟩ := Set.ext_iff.mp hA.1.spectrum_real_eq_range_eigenvalues x |>.mp hx
    exact hA.eigenvalues_nonneg _
  simp [Real.mul_self_sqrt this]

lemma cfc_conjTranspose {n : ℕ} (f : ℝ → ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (cfc f A)ᴴ = cfc f A := by
  have h : IsSelfAdjoint (cfc f A) := cfc_predicate f A
  exact h.star_eq

lemma ipNorm_eq {n : ℕ} {p : ℝ} (hp : 0 < p) (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.PosSemidef) :
    ipNorm p X = (∑ i, (hX.1.eigenvalues i) ^ (p / 2)) ^ (1 / p) := by
  unfold ipNorm lpNorm QAlgorithms.Papers.Independent.Information100.P50.schattenNorm
  rw [if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, cfc_conjTranspose,
    sqrt_mul_sqrt X hX, trace_cfc_re X hX.1]
  rfl

lemma posSemidef_cfc {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (g : ℝ → ℝ)
    (hg : ∀ i, 0 ≤ g (hX.eigenvalues i)) : (cfc g X).PosSemidef := by
  rw [hX.cfc_eq g, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal (RCLike.ofReal ∘ g ∘ hX.eigenvalues) : Matrix (Fin n) (Fin n) ℂ).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [Function.comp_apply, Pi.zero_apply]
    exact Complex.zero_le_real.mpr (hg i)
  have := hd.mul_mul_conjTranspose_same (hX.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  simpa [Matrix.star_eq_conjTranspose] using this

lemma tangent_ineq_strict {q : ℝ} (hq : 1 < q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    q * b ^ (q - 1) * (a - b) < a ^ q - b ^ q := by
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · subst hb0
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hab)
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    simp only [mul_zero, zero_mul, sub_zero]
    exact Real.rpow_pos_of_pos hapos q
  · set s := a / b - 1 with hs
    have hs1 : -1 ≤ s := by
      have : 0 ≤ a / b := div_nonneg ha hb
      linarith
    have hs0 : s ≠ 0 := by
      intro h
      apply hab
      have : a / b = 1 := by linarith
      field_simp at this
      linarith
    have hB := one_add_mul_self_lt_rpow_one_add hs1 hs0 hq
    have hbq : 0 < b ^ q := Real.rpow_pos_of_pos hbpos q
    have h1 : 1 + s = a / b := by rw [hs]; ring
    rw [h1, Real.div_rpow ha hb] at hB
    have h2 : b ^ q = b ^ (q - 1) * b := by
      rw [← Real.rpow_add_one (ne_of_gt hbpos)]
      ring_nf
    have key : (1 + q * s) * b ^ q < a ^ q := by
      have := mul_lt_mul_of_pos_right hB hbq
      rwa [div_mul_cancel₀ _ (ne_of_gt hbq)] at this
    have h3 : q * s * b ^ q = q * b ^ (q - 1) * (a - b) := by
      rw [h2, hs]
      field_simp
    nlinarith [key, h3]

lemma tangent_ineq {q : ℝ} (hq : 1 < q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q * b ^ (q - 1) * (a - b) ≤ a ^ q - b ^ q := by
  rcases eq_or_ne a b with h | h
  · subst h; simp
  · exact (tangent_ineq_strict hq ha hb h).le

lemma unitary_row_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (hW : W * star W = 1) (i : Fin n) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun hW i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ j, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.star_apply, ← Complex.mul_conj]
    rfl
  exact_mod_cast h2

lemma unitary_col_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (hW : star W * W = 1) (j : Fin n) :
    ∑ i, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun hW j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ i, ((Complex.normSq (W i j) : ℝ) : ℂ) = 1 := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.star_apply, ← Complex.mul_conj, mul_comm]
    rfl
  exact_mod_cast h2

lemma conj_diag_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (i : Fin n) :
    ((W * (Matrix.diagonal (RCLike.ofReal ∘ d) : Matrix (Fin n) (Fin n) ℂ) * star W) i i).re
      = ∑ j, Complex.normSq (W i j) * d j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  have : W i j * (RCLike.ofReal (d j) : ℂ) * star (W i j)
      = ((Complex.normSq (W i j) * d j : ℝ) : ℂ) := by
    rw [mul_comm (W i j), mul_assoc]
    have h1 : W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) := Complex.mul_conj (W i j)
    rw [h1]
    push_cast
    rw [mul_comm]
    rfl
  rw [this, Complex.ofReal_re]

/-- The combinatorial heart: doubly-stochastic weights. -/
lemma ds_ineq {n : ℕ} {q : ℝ} (hq : 1 < q) (P : Fin n → Fin n → ℝ) (a b : Fin n → ℝ)
    (hP0 : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hcol : ∀ j, ∑ i, P i j = 1)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ i, 0 ≤ b i)
    (hg : ∀ i, 0 ≤ ∑ j, P i j * a j - b i)
    (hpos : 0 < ∑ i, (∑ j, P i j * a j - b i)) :
    ∑ i, b i ^ q < ∑ j, a j ^ q := by
  set T : Fin n → Fin n → ℝ := fun i j => a j ^ q - b i ^ q - q * b i ^ (q - 1) * (a j - b i)
    with hTdef
  have hT0 : ∀ i j, 0 ≤ T i j := fun i j => by
    have := tangent_ineq hq (ha j) (hb i); simp only [hTdef]; linarith
  -- identity
  have hid : ∑ j, a j ^ q - ∑ i, b i ^ q
      = ∑ i, ∑ j, P i j * T i j + ∑ i, q * b i ^ (q - 1) * (∑ j, P i j * a j - b i) := by
    have e1 : ∑ i, ∑ j, P i j * a j ^ q = ∑ j, a j ^ q := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, hcol j, one_mul]
    have e2 : ∀ i, ∑ j, P i j * b i ^ q = b i ^ q := by
      intro i
      rw [← Finset.sum_mul, hrow i, one_mul]
    have e3 : ∀ i, ∑ j, P i j * (q * b i ^ (q - 1) * (a j - b i))
        = q * b i ^ (q - 1) * (∑ j, P i j * a j - b i) := by
      intro i
      have : ∑ j, P i j * a j - b i = ∑ j, P i j * a j - ∑ j, P i j * b i := by
        rw [← Finset.sum_mul, hrow i, one_mul]
      rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have e4 : ∀ i, ∑ j, P i j * T i j
        = ∑ j, P i j * a j ^ q - b i ^ q - q * b i ^ (q - 1) * (∑ j, P i j * a j - b i) := by
      intro i
      rw [← e2 i, ← e3 i, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hTdef]
      ring
    simp_rw [e4]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, e1]
    ring
  -- existence of a strictly positive term
  have hex : ∃ i j, P i j ≠ 0 ∧ a j ≠ b i := by
    have h1 : ∑ i, (∑ j, P i j * (a j - b i)) ≠ 0 := by
      have : ∀ i, ∑ j, P i j * (a j - b i) = ∑ j, P i j * a j - b i := by
        intro i
        have : ∑ j, P i j * (a j - b i) = ∑ j, P i j * a j - ∑ j, P i j * b i := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _; ring
        rw [this, ← Finset.sum_mul, hrow i, one_mul]
      simp_rw [this]
      exact ne_of_gt hpos
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    refine ⟨i, j, ?_, ?_⟩
    · intro h; apply hj; rw [h, zero_mul]
    · intro h; apply hj; rw [h, sub_self, mul_zero]
  obtain ⟨i₀, j₀, hP, hab⟩ := hex
  have hS1 : 0 < ∑ i, ∑ j, P i j * T i j := by
    apply Finset.sum_pos'
    · intro i _
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hP0 i j) (hT0 i j))
    · refine ⟨i₀, Finset.mem_univ _, ?_⟩
      apply Finset.sum_pos'
      · intro j _
        exact mul_nonneg (hP0 i₀ j) (hT0 i₀ j)
      · refine ⟨j₀, Finset.mem_univ _, ?_⟩
        apply mul_pos (lt_of_le_of_ne (hP0 i₀ j₀) (Ne.symm hP))
        have := tangent_ineq_strict hq (ha j₀) (hb i₀) hab
        simp only [hTdef]; linarith
  have hS2 : 0 ≤ ∑ i, q * b i ^ (q - 1) * (∑ j, P i j * a j - b i) := by
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hb i) _)) (hg i)
  linarith

lemma strict_trace_ineq {n : ℕ} {q : ℝ} (hq : 1 < q) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hAB : (A - B).PosSemidef)
    (htr : 0 < (A - B).trace.re) :
    ∑ i, (hB.1.eigenvalues i) ^ q < ∑ j, (hA.1.eigenvalues j) ^ q := by
  set a := hA.1.eigenvalues with ha_def
  set b := hB.1.eigenvalues with hb_def
  set V : Matrix (Fin n) (Fin n) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hV
  set U : Matrix (Fin n) (Fin n) ℂ := (hB.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) with hU
  set W := star U * V with hW
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hVV : star V * V = 1 := Unitary.coe_star_mul_self _
  have hVV' : V * star V = 1 := Unitary.coe_mul_star_self _
  have hWs : star W = star V * U := by rw [hW, star_mul, star_star]
  have hWW : W * star W = 1 := by
    rw [hWs, hW]
    calc star U * V * (star V * U) = star U * (V * star V) * U := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV', Matrix.mul_one, hUU]
  have hWW' : star W * W = 1 := by
    rw [hWs, hW]
    calc star V * U * (star U * V) = star V * (U * star U) * V := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, hVV]
  have hAeq : A = V * (Matrix.diagonal (RCLike.ofReal ∘ a) : Matrix (Fin n) (Fin n) ℂ) * star V := by
    have := hA.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hBeq : star U * B * U = (Matrix.diagonal (RCLike.ofReal ∘ b) : Matrix (Fin n) (Fin n) ℂ) := by
    have := hB.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    exact this
  have hUAU : star U * A * U
      = W * (Matrix.diagonal (RCLike.ofReal ∘ a) : Matrix (Fin n) (Fin n) ℂ) * star W := by
    rw [hWs, hW]
    conv_lhs => rw [hAeq]
    simp only [Matrix.mul_assoc]
  set P : Fin n → Fin n → ℝ := fun i j => Complex.normSq (W i j) with hP
  have hdiag : ∀ i, ((star U * (A - B) * U) i i).re = ∑ j, P i j * a j - b i := by
    intro i
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Complex.sub_re, hUAU, hBeq,
      conj_diag_apply]
    simp [Matrix.diagonal_apply_eq]
    rfl
  apply ds_ineq hq P a b (fun i j => Complex.normSq_nonneg _) (unitary_row_sum W hWW)
    (unitary_col_sum W hWW') (fun j => hA.eigenvalues_nonneg j) (fun i => hB.eigenvalues_nonneg i)
  · intro i
    rw [← hdiag i]
    have hpsd : (Uᴴ * (A - B) * U).PosSemidef := hAB.conjTranspose_mul_mul_same U
    have := hpsd.diag_nonneg (i := i)
    rw [← Matrix.star_eq_conjTranspose] at this
    exact (Complex.nonneg_iff.mp this).1
  · have : ∑ i, (∑ j, P i j * a j - b i) = (star U * (A - B) * U).trace.re := by
      rw [Matrix.trace, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.diag_apply, hdiag i]
    rw [this, Matrix.trace_mul_cycle, hUU', Matrix.one_mul]
    exact htr

section ip
variable {n : ℕ} {M : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)}
    {𝔛 : Type*} [AddCommGroup 𝔛] [Module ℂ 𝔛]
    {act : 𝔛 → Matrix (Fin n) (Fin n) ℂ → 𝔛} (ip : LpInnerProduct M 𝔛 act)

lemma ip_sub_left (a b c : 𝔛) : ip.ip (a - b) c = ip.ip a c - ip.ip b c := by
  have h := ip.ip_add_left (a - b) b c
  rw [sub_add_cancel] at h
  rw [h]; abel

lemma ip_sub_right (a b c : 𝔛) : ip.ip a (b - c) = ip.ip a b - ip.ip a c := by
  have h := ip.ip_add_right a (b - c) c
  rw [sub_add_cancel] at h
  rw [h]; abel

lemma ip_zero_zero : ip.ip (0 : 𝔛) 0 = 0 := by
  have h := ip.ip_add_left (0 : 𝔛) 0 0
  rw [add_zero] at h
  simpa using h

lemma ip_act_left (a b : 𝔛) (x : Matrix (Fin n) (Fin n) ℂ) (hx : x ∈ M) :
    ip.ip (act a x) b = xᴴ * ip.ip a b := by
  rw [ip.ip_conj, ip.ip_act _ _ _ hx, Matrix.conjTranspose_mul, ← ip.ip_conj]

end ip

end P2M_8e87ead8

open P2M_8e87ead8

theorem solution {n : ℕ} (M : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ))
    {p : ℝ} (hp : 2 < p)
    {𝔛 : Type*} [AddCommGroup 𝔛] [Module ℂ 𝔛]
    (act : 𝔛 → Matrix (Fin n) (Fin n) ℂ → 𝔛) (ip : LpInnerProduct M 𝔛 act)
    (hX : IsLpModule p M act ip)
    {ι : Type*} (ξ : ι → 𝔛) (horth : ∀ α β, α ≠ β → ip.ip (ξ α) (ξ β) = 0)
    (ζ : 𝔛) (hbest : ∀ η ∈ gaugeClosure p ip (spanSet M act ξ), gauge p ip ζ ≤ gauge p ip (ζ - η)) :
    ∀ l : ι, ip.ip ζ (ξ l) = 0 := by
  classical
  intro l
  by_contra hC
  have hp0 : 0 < p := by linarith
  set C := ip.ip ζ (ξ l) with hCdef
  set D := ip.ip (ξ l) (ξ l) with hDdef
  set A := ip.ip ζ ζ with hAdef
  have hCM : C ∈ M := ip.ip_mem _ _
  have hDpos : D.PosSemidef := ip.ip_pos (ξ l)
  have hApos : A.PosSemidef := ip.ip_pos ζ
  have hDH : Dᴴ = D := hDpos.1
  set d := hDpos.1.eigenvalues with hd_def
  have hd0 : ∀ i, 0 ≤ d i := fun i => hDpos.eigenvalues_nonneg i
  set t : ℝ := 1 / (1 + ∑ i, d i) with ht_def
  have hsum0 : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd0 i)
  have ht : 0 < t := by rw [ht_def]; positivity
  have htd : ∀ i, 0 ≤ 1 - t * d i := by
    intro i
    have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => hd0 j) (Finset.mem_univ i)
    rw [ht_def, div_mul_eq_mul_div, one_mul, sub_nonneg, div_le_one (by linarith)]
    linarith
  set x : Matrix (Fin n) (Fin n) ℂ := (t : ℂ) • Cᴴ with hxdef
  have hxM : x ∈ M := by
    have : Cᴴ ∈ M := by
      have := star_mem hCM
      rwa [Matrix.star_eq_conjTranspose] at this
    exact M.smul_mem this _
  set η := act (ξ l) x with hηdef
  -- η lies in the closure of the span
  have hη : η ∈ gaugeClosure p ip (spanSet M act ξ) := by
    intro ε hε
    refine ⟨η, ?_, ?_⟩
    · refine ⟨{l}, fun α => if α = l then x else 0, ?_, ?_⟩
      · intro α
        by_cases h : α = l
        · simp [h, hxM]
        · simp [h]
      · simp [hηdef]
    · rw [sub_self]
      unfold NCLpModules.Principal.gauge
      rw [ip_zero_zero, ipNorm_eq hp0 0 Matrix.PosSemidef.zero]
      have h0 : (Matrix.PosSemidef.zero : (0 : Matrix (Fin n) (Fin n) ℂ).PosSemidef).1.eigenvalues = 0 :=
        (Matrix.PosSemidef.zero.1.eigenvalues_eq_zero_iff).mpr rfl
      rw [h0]
      simp only [Pi.zero_apply]
      rw [Real.zero_rpow (by linarith), Finset.sum_const_zero, Real.zero_rpow (by positivity)]
      exact hε
  have h1 := hbest η hη
  -- compute the inner product of ζ - η
  set E : Matrix (Fin n) (Fin n) ℂ :=
    (t : ℂ) • (C * Cᴴ) + (t : ℂ) • (C * (1 - (t : ℂ) • D) * Cᴴ) with hEdef
  have hB : ip.ip (ζ - η) (ζ - η) = A - E := by
    have e1 : ip.ip ζ η = (t : ℂ) • (C * Cᴴ) := by
      rw [hηdef, ip.ip_act _ _ _ hxM, hxdef, Matrix.mul_smul]
    have e2 : ip.ip η ζ = (t : ℂ) • (C * Cᴴ) := by
      rw [ip.ip_conj, e1, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp
    have e3 : ip.ip η η = ((t : ℂ) * (t : ℂ)) • (C * D * Cᴴ) := by
      rw [hηdef, ip_act_left ip _ _ _ hxM, ip.ip_act _ _ _ hxM, hxdef]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
      simp only [Complex.star_def, Complex.conj_ofReal]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      rfl
    rw [ip_sub_left, ip_sub_right, ip_sub_right, e1, e2, e3, hEdef]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_sub, smul_smul]
    abel
  -- E is positive semidefinite with positive trace
  have hED : (1 - (t : ℂ) • D).PosSemidef := by
    have hcfc : cfc (fun x : ℝ => 1 - t * x) D = 1 - (t : ℂ) • D := by
      have hDsa : IsSelfAdjoint D := hDpos.1
      rw [cfc_sub (fun _ => (1:ℝ)) (fun x => t * x) D, cfc_const_one ℝ D hDsa,
        cfc_const_mul_id t D hDsa]
      rw [Complex.coe_smul]
    rw [← hcfc]
    exact posSemidef_cfc D hDpos.1 _ htd
  have htC : (0 : ℂ) ≤ (t : ℂ) := by exact_mod_cast ht.le
  have hE : E.PosSemidef := by
    apply Matrix.PosSemidef.add
    · exact (Matrix.posSemidef_self_mul_conjTranspose C).smul htC
    · exact (hED.mul_mul_conjTranspose_same C).smul htC
  have hEtr : 0 < E.trace.re := by
    have hCC : (C * Cᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose C
    have h1 : 0 < (C * Cᴴ).trace.re := by
      have hnn := Complex.nonneg_iff.mp hCC.trace_nonneg
      have hne : (C * Cᴴ).trace ≠ 0 := by
        rw [Ne, hCC.trace_eq_zero_iff, Matrix.self_mul_conjTranspose_eq_zero]
        exact hC
      rcases lt_or_eq_of_le hnn.1 with h | h
      · exact h
      · exfalso; apply hne
        apply Complex.ext
        · simp [← h]
        · simp [← hnn.2]
    have h2 : 0 ≤ (C * (1 - (t : ℂ) • D) * Cᴴ).trace.re :=
      (Complex.nonneg_iff.mp (hED.mul_mul_conjTranspose_same C).trace_nonneg).1
    rw [hEdef, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
      smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have := mul_pos ht h1
    have := mul_nonneg ht.le h2
    linarith
  -- the strict trace inequality contradicts best approximation
  have hBpos : (ip.ip (ζ - η) (ζ - η)).PosSemidef := ip.ip_pos _
  have hAB : A - ip.ip (ζ - η) (ζ - η) = E := by rw [hB]; abel
  have hq : 1 < p / 2 := by linarith
  have hlt := strict_trace_ineq hq A (ip.ip (ζ - η) (ζ - η)) hApos hBpos (hAB ▸ hE)
    (by rw [hAB]; exact hEtr)
  unfold NCLpModules.Principal.gauge at h1
  rw [ipNorm_eq hp0 A hApos, ipNorm_eq hp0 _ hBpos] at h1
  have hlt2 := Real.rpow_lt_rpow
    (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (hBpos.eigenvalues_nonneg i) (p / 2))) hlt
    (show (0:ℝ) < 1 / p by positivity)
  exact absurd h1 (not_le.mpr hlt2)
