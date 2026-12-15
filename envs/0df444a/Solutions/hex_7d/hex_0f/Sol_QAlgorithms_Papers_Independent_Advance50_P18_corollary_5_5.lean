-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P18.corollary_5_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:28:17.44183+00:00
-- url     : https://prove2.me/submissions/e4008998-adbf-4cc0-8fba-7a170c4766f5

import Definitions.hex_f4.hex_10.Def_QAlgorithms_Papers_Independent_Advance50_P18

open Real
open scoped ComplexConjugate

lemma jensen_sub {κ : Type*} [Fintype κ] (t x : κ → ℝ) (ht : ∀ j, 0 ≤ t j)
    (hs : ∑ j, t j ≤ 1) (hx : ∀ j, 0 ≤ x j) :
    ∑ j, t j * negMulLog (x j) ≤ negMulLog (∑ j, t j * x j) := by
  set s := ∑ j, t j with hsdef
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun j _ => ht j) : 0 ≤ s) with h0 | hpos
  · have : ∀ j, t j = 0 := by
      intro j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ht j)).mp h0.symm j (Finset.mem_univ _)
      exact this
    simp [this]
  · have hc := concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun j => t j / s)
      (p := x) (fun j _ => div_nonneg (ht j) hpos.le)
      (by rw [← Finset.sum_div, div_self hpos.ne'])
      (fun j _ => Set.mem_Ici.mpr (hx j))
    simp only [smul_eq_mul] at hc
    have hs0 : s ≠ 0 := ne_of_gt hpos
    set y := ∑ j, t j * x j
    have hy : ∑ j, t j / s * x j = y * s⁻¹ := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hy, negMulLog_mul] at hc
    have hl : ∑ j, t j * negMulLog (x j) = s * ∑ j, t j / s * negMulLog (x j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by field_simp
    rw [hl]
    have h1 : s * (s⁻¹ * negMulLog y + y * negMulLog s⁻¹) = negMulLog y + y * Real.log s := by
      simp only [negMulLog, Real.log_inv]
      field_simp
    have hy0 : 0 ≤ y := Finset.sum_nonneg fun j _ => mul_nonneg (ht j) (hx j)
    have hlog : Real.log s ≤ 0 := Real.log_nonpos hpos.le hs
    nlinarith [mul_le_mul_of_nonneg_left hc hpos.le, mul_nonpos_of_nonneg_of_nonpos hy0 hlog]

lemma stoch_ineq {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → ℝ) (x : κ → ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hrow : ∀ i, ∑ j, T i j ≤ 1) (hx : ∀ j, 0 ≤ x j)
    (hcol : ∀ j, x j ≠ 0 → ∑ i, T i j = 1) :
    ∑ j, negMulLog (x j) ≤ ∑ i, negMulLog (∑ j, T i j * x j) := by
  calc ∑ j, negMulLog (x j) = ∑ i, ∑ j, T i j * negMulLog (x j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        by_cases h : x j = 0
        · simp [h]
        · rw [hcol j h, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => jensen_sub _ _ (hT i) (hrow i) hx

lemma lam_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (c : ι → κ → ℂ) (lam : ι → ℝ)
    (horth : ∀ i l, ∑ j, c i j * conj (c l j) = if i = l then (lam i : ℂ) else 0) (i : ι) :
    lam i = ∑ j, ‖c i j‖ ^ 2 := by
  have h := horth i i
  simp only [if_true, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h.symm

lemma bessel_row {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (c : ι → κ → ℂ) (lam : ι → ℝ)
    (horth : ∀ i l, ∑ j, c i j * conj (c l j) = if i = l then (lam i : ℂ) else 0) (k : κ) :
    ∑ i, ‖c i k‖ ^ 2 / lam i ≤ 1 := by
  set s := ∑ i, ‖c i k‖ ^ 2 / lam i with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _)
    (by rw [lam_nonneg c lam horth i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set v : κ → ℂ := fun k' => ∑ i, conj (c i k) * c i k' / (lam i : ℂ) with hv
  have hvk : v k = (s : ℂ) := by
    simp only [hv, hs]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hzero : ∀ i, lam i = 0 → ∀ j, c i j = 0 := by
    intro i hi j
    have := lam_nonneg c lam horth i
    rw [hi] at this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖c i j‖)).mp this.symm j
      (Finset.mem_univ _)
    simpa using h2
  have hsum : ∑ k', v k' * conj (v k') = (s : ℂ) := by
    simp only [hv, map_sum, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hs]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have : ∀ y, ∑ x, conj (c y k) * c y x / (lam y : ℂ) * (c i k * conj (c i x) / (lam i : ℂ))
        = conj (c y k) * c i k / ((lam y : ℂ) * lam i) * ∑ x, c y x * conj (c i x) := by
      intro y; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => by ring
    simp only [this, horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    by_cases h : lam i = 0
    · simp [h]
    · have : (lam i : ℂ) ≠ 0 := by exact_mod_cast h
      push_cast
      field_simp
  have hle : ‖v k‖ ^ 2 ≤ ∑ k', ‖v k'‖ ^ 2 :=
    Finset.single_le_sum (f := fun k' => ‖v k'‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have hsum' : ∑ k', ‖v k'‖ ^ 2 = s := by
    have : ((∑ k', ‖v k'‖ ^ 2 : ℝ) : ℂ) = (s : ℂ) := by
      rw [← hsum]; push_cast
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    exact_mod_cast this
  rw [hvk, hsum', Complex.norm_real, Real.norm_eq_abs, sq_abs] at hle
  nlinarith

lemma upper_entropy {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (c : ι → κ → ℂ)
    (lam : ι → ℝ) (w : κ → ℝ)
    (horth : ∀ i l, ∑ j, c i j * conj (c l j) = if i = l then (lam i : ℂ) else 0)
    (hcol : ∀ j, ∑ i, ‖c i j‖ ^ 2 = w j) :
    ∑ i, negMulLog (lam i) ≤ ∑ j, negMulLog (w j) := by
  have hl0 : ∀ i, 0 ≤ lam i := fun i => by
    rw [lam_nonneg c lam horth i]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero : ∀ i, lam i = 0 → ∀ j, c i j = 0 := by
    intro i hi j
    have := lam_nonneg c lam horth i
    rw [hi] at this
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖c i j‖)).mp this.symm j
      (Finset.mem_univ _)
    simpa using h2
  have key := stoch_ineq (fun j i => ‖c i j‖ ^ 2 / lam i) lam
    (fun j i => div_nonneg (sq_nonneg _) (hl0 i)) (fun j => bessel_row c lam horth j) hl0
    (by
      intro i hi
      rw [← Finset.sum_div, ← lam_nonneg c lam horth i, div_self hi])
  convert key using 2 with j _
  congr 1
  rw [← hcol j]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : lam i = 0
  · simp [h, hzero i h j]
  · field_simp

lemma lower_entropy {K ι J : Type*} [Fintype K] [Fintype ι] [Fintype J]
    (T : K → ι → J → ℝ) (p : K → ℝ) (ν : J → ℝ) (lam : ι → ℝ)
    (hT : ∀ k i j, 0 ≤ T k i j) (hrow : ∀ k i, ∑ j, T k i j = 1) (hcol : ∀ k j, ∑ i, T k i j = 1)
    (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) (hν : ∀ j, 0 ≤ ν j)
    (hlam : ∀ i, lam i = ∑ k, p k * ∑ j, T k i j * ν j) :
    ∑ j, negMulLog (ν j) ≤ ∑ i, negMulLog (lam i) := by
  calc ∑ j, negMulLog (ν j) = ∑ k, p k * ∑ j, negMulLog (ν j) := by rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ ∑ k, p k * ∑ i, negMulLog (∑ j, T k i j * ν j) := by
        refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hp k)
        exact stoch_ineq (T k) ν (hT k) (fun i => (hrow k i).le) hν (fun j _ => hcol k j)
    _ = ∑ i, ∑ k, p k * negMulLog (∑ j, T k i j * ν j) := by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    _ ≤ ∑ i, negMulLog (lam i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hlam i]
        exact jensen_sub p _ hp hp1.le (fun k => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hT k i j) (hν j))

open QAlgorithms QAlgorithms.Papers.Independent.Advance50.P18

lemma normsq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]; rfl

lemma col_norm {J : Type*} [Fintype J] [DecidableEq J] (U : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (j : J) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have : ((∑ i, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← normsq_cast]; push_cast; ring
  exact_mod_cast this

lemma row_norm {J : Type*} [Fintype J] [DecidableEq J] (U : Matrix J J ℂ)
    (hU : U ∈ Matrix.unitaryGroup J ℂ) (i : J) : ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have : ((∑ j, ‖U i j‖ ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := normsq_cast (U i j); rw [mul_comm]; exact_mod_cast this
  exact_mod_cast this

lemma conj_diag_apply {J : Type*} [Fintype J] [DecidableEq J] (C : Matrix J J ℂ) (d : J → ℝ)
    (i l : J) :
    (C * Matrix.diagonal (fun j => (d j : ℂ)) * C.conjTranspose) i l
      = ∑ j, C i j * (d j : ℂ) * conj (C l j) := by
  rw [Matrix.mul_apply]; simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

lemma kron_decomp {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (anc : Matrix A A ℂ) (hA : anc.IsHermitian) (x : X) :
    Matrix.kronecker (pureDensity (ket x)) anc =
      Matrix.kronecker (1 : Matrix X X ℂ) (hA.eigenvectorUnitary : Matrix A A ℂ) *
      Matrix.diagonal (fun j : X × A => (((if j.1 = x then hA.eigenvalues j.2 else 0 : ℝ)) : ℂ)) *
      (Matrix.kronecker (1 : Matrix X X ℂ) (hA.eigenvectorUnitary : Matrix A A ℂ)).conjTranspose := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hP : pureDensity (ket x) = (1 : Matrix X X ℂ) * pureDensity (ket x) * 1 := by simp
  rw [hP, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  congr 2
  ext ⟨y, b⟩ ⟨y', b'⟩
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, pureDensity, ket,
    Matrix.of_apply, mul_one, one_mul, Function.comp_apply, Prod.mk.injEq]
  by_cases h1 : y = x <;> by_cases h2 : y' = x <;> by_cases h3 : b = b' <;>
    simp [h1, h2, h3, EuclideanSpace.single_apply]
  · subst h1; intro h; exact absurd h.symm h2

lemma kron_unitary {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (W : Matrix A A ℂ) (hW : W ∈ Matrix.unitaryGroup A ℂ) :
    Matrix.kronecker (1 : Matrix X X ℂ) W ∈ Matrix.unitaryGroup (X × A) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hW' := Matrix.mem_unitaryGroup_iff'.mp hW
  simp only [Matrix.kronecker, Matrix.star_eq_conjTranspose] at hW' ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
    one_mul, hW', Matrix.one_kronecker_one]

lemma negMulLog_sum_split {K J : Type*} [Fintype K] [Fintype J] (p : K → ℝ) (d : J → ℝ)
    (hp1 : ∑ k, p k = 1) (hd1 : ∑ j, d j = 1) :
    ∑ kj : K × J, negMulLog (p kj.1 * d kj.2) = ∑ k, negMulLog (p k) + ∑ j, negMulLog (d j) := by
  rw [Fintype.sum_prod_type]
  simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hd1, hp1,
    mul_one, one_mul]

open scoped ComplexOrder in
theorem core {K X A : Type*} [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype A] [DecidableEq A]
    (E : KeyedUnitaryEnsemble K (X × A)) (anc : Matrix A A ℂ) (rho0 : Matrix (X × A) (X × A) ℂ)
    (h : PQC (classicalSource X) E anc rho0) :
    Real.log (Fintype.card X) ≤ ∑ k, negMulLog (E.p k) := by
  obtain ⟨⟨hp0, hp1, hU⟩, hanc, hrho, hS⟩ := h
  have hx : ∀ x : X, encrypt E (Matrix.kronecker (pureDensity (ket x)) anc) = rho0 :=
    fun x => (hS _ ⟨x, rfl⟩).2
  have hA : anc.IsHermitian := hanc.1.isHermitian
  set μ := hA.eigenvalues with hμdef
  have hμ0 : ∀ a, 0 ≤ μ a := hanc.1.eigenvalues_nonneg
  have hμ1 : ∑ a, μ a = 1 := by
    have := hA.trace_eq_sum_eigenvalues
    rw [hanc.2] at this
    simpa [hμdef] using (congrArg Complex.re this).symm
  have hR : rho0.IsHermitian := hrho.1.isHermitian
  set lam := hR.eigenvalues with hlamdef
  set Q : Matrix (X × A) (X × A) ℂ := (hR.eigenvectorUnitary : Matrix (X × A) (X × A) ℂ) with hQ
  set V := Matrix.kronecker (1 : Matrix X X ℂ) (hA.eigenvectorUnitary : Matrix A A ℂ) with hV
  have hVu : V ∈ Matrix.unitaryGroup (X × A) ℂ := kron_unitary _ (hA.eigenvectorUnitary).2
  set C : K → Matrix (X × A) (X × A) ℂ := fun k => star Q * E.U k * V with hCdef
  have hC : ∀ k, C k ∈ Matrix.unitaryGroup (X × A) ℂ := fun k =>
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem (hR.eigenvectorUnitary).2) (hU k)) hVu
  set d : X → X × A → ℝ := fun x j => if j.1 = x then μ j.2 else 0 with hd
  have hdiag : star Q * rho0 * Q = Matrix.diagonal (RCLike.ofReal ∘ lam) := by
    have := hR.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa using this
  have central : ∀ x i l, ∑ k, (E.p k : ℂ) * ∑ j, C k i j * (d x j : ℂ) * conj (C k l j)
      = if i = l then (lam i : ℂ) else 0 := by
    intro x i l
    have e1 : star Q * rho0 * Q = ∑ k, (E.p k : ℂ) •
        (C k * Matrix.diagonal (fun j => (d x j : ℂ)) * (C k).conjTranspose) := by
      rw [← hx x, encrypt, kron_decomp anc hA x]
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hCdef,
        Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
      rfl
    have e2 := congrFun (congrFun e1 i) l
    rw [hdiag] at e2
    simp only [Matrix.sum_apply, Matrix.smul_apply, conj_diag_apply, smul_eq_mul] at e2
    rw [← e2, Matrix.diagonal_apply]
    simp
  have hd0 : ∀ x j, 0 ≤ d x j := fun x j => by
    simp only [hd]; split_ifs
    · exact hμ0 _
    · exact le_refl _
  -- upper bound
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  have hup := upper_entropy (fun i (kj : K × (X × A)) =>
      ((Real.sqrt (E.p kj.1 * d x0 kj.2) : ℝ) : ℂ) * C kj.1 i kj.2) lam
      (fun kj => E.p kj.1 * d x0 kj.2)
      (by
        intro i l
        rw [← central x0 i l, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, Complex.conj_ofReal]
        have hw : ((Real.sqrt (E.p k * d x0 j) : ℝ) : ℂ) * ((Real.sqrt (E.p k * d x0 j) : ℝ) : ℂ)
            = (E.p k : ℂ) * (d x0 j : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (hp0 k) (hd0 x0 j))]; push_cast; ring
        linear_combination (C k i j * conj (C k l j)) * hw)
      (by
        intro kj
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [← Finset.mul_sum, col_norm _ (hC kj.1), Real.sq_sqrt (mul_nonneg (hp0 _) (hd0 _ _)),
          mul_one])
  have hdsum : ∑ j, d x0 j = 1 := by
    simp only [hd, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']; simp [hμ1]
  have hdphi : ∑ j, negMulLog (d x0 j) = ∑ a, negMulLog (μ a) := by
    simp only [hd, Fintype.sum_prod_type, apply_ite negMulLog, negMulLog_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    rw [Finset.sum_ite_eq']; simp
  rw [negMulLog_sum_split (fun k => E.p k) (d x0) hp1 hdsum, hdphi] at hup
  -- lower bound
  set c : ℝ := (Fintype.card X : ℝ) with hc
  have hcpos : 0 < c := by simp [hc, Fintype.card_pos]
  have hlow := lower_entropy (fun k i j => ‖C k i j‖ ^ 2) E.p (fun j => c⁻¹ * μ j.2) lam
    (fun _ _ _ => sq_nonneg _) (fun k i => row_norm _ (hC k) i) (fun k j => col_norm _ (hC k) j)
    hp0 hp1 (fun j => mul_nonneg (inv_nonneg.mpr hcpos.le) (hμ0 _))
    (by
      intro i
      have hreal : ∀ x, lam i = ∑ k, E.p k * ∑ j, ‖C k i j‖ ^ 2 * d x j := by
        intro x
        have h1 := central x i i
        simp only [if_true] at h1
        have h2 : ((∑ k, E.p k * ∑ j, ‖C k i j‖ ^ 2 * d x j : ℝ) : ℂ) = (lam i : ℂ) := by
          rw [← h1]; push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have := normsq_cast (C k i j); push_cast at this
          rw [this, Complex.star_def]; ring
        exact_mod_cast h2.symm
      have hav : lam i = c⁻¹ * ∑ x : X, lam i := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hc]; field_simp
      rw [hav]
      conv_lhs => arg 2; arg 2; ext x; rw [hreal x]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hdx : ∀ j : X × A, ∑ x : X, ‖C k i j‖ ^ 2 * d x j = ‖C k i j‖ ^ 2 * μ j.2 := by
        intro j; rw [← Finset.mul_sum]; congr 1; simp [hd]
      simp only [hdx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring)
  have hnu : ∑ j : X × A, negMulLog (c⁻¹ * μ j.2) = Real.log c + ∑ a, negMulLog (μ a) := by
    rw [Fintype.sum_prod_type]
    simp only [negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hμ1, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hc]
    simp only [negMulLog, Real.log_inv]
    rw [← Finset.sum_mul, hμ1]
    field_simp
  rw [hnu] at hlow
  linarith

lemma keyEntropy_eq {K : Type*} [Fintype K] (p : K → ℝ) :
    keyEntropy p = (∑ k, negMulLog (p k)) / Real.log 2 := by
  unfold keyEntropy
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · simp [h]
  · simp only [negMulLog]; ring

theorem bits_bound {m a N : ℕ}
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits m × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits m × Qubits a) (Qubits m × Qubits a) ℂ))
    (h : PQC (classicalSource (Qubits m)) E anc rho0) :
    (m : ℝ) ≤ keyEntropy E.p := by
  have hc := core E anc rho0 h
  rw [keyEntropy_eq, le_div_iff₀ (Real.log_pos one_lt_two)]
  have : Real.log (Fintype.card (Qubits m)) = m * Real.log 2 := by
    simp [Real.log_pow]
  linarith

lemma entropy_le_log {N : ℕ} (p : Fin N → ℝ) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    ∑ k, negMulLog (p k) ≤ Real.log N := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hp1
    · exact h
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hj := jensen_sub (fun _ : Fin N => (N : ℝ)⁻¹) p (fun _ => inv_nonneg.mpr hNr.le)
    (by simp [Finset.sum_const, Finset.card_univ]; field_simp; rfl) hp0
  rw [← Finset.mul_sum, ← Finset.mul_sum, hp1, mul_one] at hj
  simp only [negMulLog, Real.log_inv] at hj
  have : (N : ℝ)⁻¹ * ∑ k, -p k * Real.log (p k) ≤ (N : ℝ)⁻¹ * Real.log N := by linarith
  have h2 := (mul_le_mul_iff_of_pos_left (inv_pos.mpr hNr)).mp this
  simpa [negMulLog] using h2

lemma ket_mem_real {n : ℕ} (x : Qubits n) : ket x ∈ realProductSource n := by
  refine ⟨fun j => if x j then Real.pi / 2 else 0, fun j => ?_, ?_⟩
  · dsimp only; split_ifs <;> constructor <;> linarith [Real.pi_pos]
  · ext b
    simp only [realProductVector, ket, EuclideanSpace.single_apply]
    by_cases h : b = x
    · subst h
      rw [if_pos rfl]; symm; apply Finset.prod_eq_one; intro j _
      by_cases hb : b j <;> simp [hb]
    · obtain ⟨j, hj⟩ : ∃ j, b j ≠ x j := by
        by_contra hc; exact h (funext fun j => not_not.mp fun hj => hc ⟨j, hj⟩)
      rw [if_neg h]; symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      cases hb : b j <;> cases hx : x j <;> simp_all

theorem real_bound (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (realProductSource n) E anc rho0) :
    (n : ℝ) ≤ keyEntropy E.p ∧ 2 ^ n ≤ N := by
  have hc : PQC (classicalSource (Qubits n)) E anc rho0 := by
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    rintro psi ⟨x, rfl⟩
    exact h.2.2.2 _ (ket_mem_real x)
  have h1 := bits_bound E anc rho0 hc
  refine ⟨h1, ?_⟩
  have h2 := entropy_le_log E.p h.1.1 h.1.2.1
  rw [keyEntropy_eq, le_div_iff₀ (Real.log_pos one_lt_two)] at h1
  have h3 : Real.log ((2 : ℝ) ^ n) ≤ Real.log N := by rw [Real.log_pow]; linarith
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; have := h.1.2.1; simp at this
    · exact_mod_cast h0
  have := (Real.log_le_log_iff (by positivity) hN).mp h3
  exact_mod_cast this

theorem solution (n a N : ℕ)
    (E : KeyedUnitaryEnsemble (Fin N) (Qubits n × Qubits a))
    (anc : (Matrix (Qubits a) (Qubits a) ℂ)) (rho0 : (Matrix (Qubits n × Qubits a) (Qubits n × Qubits a) ℂ))
    (h : PQC (realProductSource n) E anc rho0) :
    (n : ℝ) ≤ keyEntropy E.p ∧ 2 ^ n ≤ N := real_bound n a N E anc rho0 h
