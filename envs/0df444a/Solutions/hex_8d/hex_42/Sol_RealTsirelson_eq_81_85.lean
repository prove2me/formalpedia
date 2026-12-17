-- Prove2me | solution 1 for RealTsirelson.eq_81_85
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:14:10.644183+00:00
-- url     : https://prove2.me/submissions/07724880-8e48-45e5-9863-b2d8ceb092b6

import Mathlib
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_df.hex_33.Def_RealTsirelson_CorrelationSets
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap

open scoped Kronecker Matrix ComplexOrder

open RealTsirelson

private lemma rt8_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rt8_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rt8_apply, RealQT.I2, RealQT.J2]

private lemma rt8_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rt8_apply, RealQT.I2, RealQT.J2]

private lemma rt8_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rt8_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rt8_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rt8_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rt8_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt8_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt8_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt8_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rt8_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rt8_apply, rt8_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rt8_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rt8_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rt8_10] using this

private lemma rt8_J {ι : Type*} [DecidableEq ι] :
    RealQT.J2 ⊗ₖ (1 : Matrix ι ι ℝ) = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt8_apply]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

/-- The phase vector `u = (1, i)`. -/
private def rt8u (s : Fin 2) : ℂ := if s = 0 then 1 else Complex.I

/-- `V : ℂ² ⊗ ℂ^d → ℂ^d`, `V(e_s ⊗ e_a) = u_s e_a`. -/
private def rt8V (ι : Type*) [DecidableEq ι] : Matrix ι (Fin 2 × ι) ℂ :=
  fun a p => if p.2 = a then rt8u p.1 else 0

private lemma rt8_V_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ)
    (a : ι) (p : Fin 2 × ι) : (rt8V ι * M) a p = ∑ s : Fin 2, rt8u s * M (s, a) p := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_eq_single a]
  · simp [rt8V]
  · intro b _ hb; simp [rt8V, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- `Γ(A) = Re(V† A V)`. -/
private lemma rt8_stdMap_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    RealQT.stdMap A = ((rt8V ι)ᴴ * A * rt8V ι).map Complex.re := by
  ext ⟨s, a⟩ ⟨t, b⟩
  rw [rt8_apply, Matrix.map_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single b]
  · rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · fin_cases s <;> fin_cases t <;>
        simp [rt8V, rt8u, Matrix.conjTranspose_apply, RealQT.I2, RealQT.J2]
    · intro c _ hc
      simp [rt8V, Matrix.conjTranspose_apply, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro c _ hc
    simp [rt8V, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- The real part of a complex positive semidefinite matrix is positive semidefinite. -/
private lemma rt8_re_posSemidef {n : Type*} [Fintype n] (M : Matrix n n ℂ) (hM : M.PosSemidef) :
    (M.map Complex.re).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    have := congrFun (congrFun hM.1 i) j
    rw [Matrix.conjTranspose_apply] at this
    rw [← this]
    simp
  · intro x
    have h := hM.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hre : (star (fun i => (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i => (x i : ℂ))).re =
        star x ⬝ᵥ (M.map Complex.re *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, star_trivial,
        Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [← hre]
    exact (Complex.nonneg_iff.mp h).1

private lemma rt8_stdMap_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.PosSemidef) : (RealQT.stdMap A).PosSemidef := by
  rw [rt8_stdMap_eq]
  exact rt8_re_posSemidef _ (hA.conjTranspose_mul_mul_same _)

/-- `V Γ(A) V† = 2A`. -/
private lemma rt8_key {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    rt8V ι * (RealQT.stdMap A).map (fun x => (x : ℂ)) * (rt8V ι)ᴴ = (2 : ℂ) • A := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [rt8_V_mul, Matrix.map_apply, rt8_apply]
  rw [Fin.sum_univ_two, Finset.sum_eq_single b, Finset.sum_eq_single b]
  · simp [rt8V, rt8u, Matrix.conjTranspose_apply, RealQT.I2, RealQT.J2, Fin.sum_univ_two]
    apply Complex.ext <;> simp <;> ring
  · intro c _ hc; simp [rt8V, Matrix.conjTranspose_apply, hc]
  · intro h; exact absurd (Finset.mem_univ b) h
  · intro c _ hc; simp [rt8V, Matrix.conjTranspose_apply, hc]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma rt8_trace_re {n : Type*} [Fintype n] (Xc : Matrix n n ℂ) (M : Matrix n n ℝ) :
    ((Xc.map Complex.re) * M).trace = (Xc * M.map (fun x => (x : ℂ))).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma rt8_map_kron {m n p q : Type*} (P : Matrix m n ℝ) (Q : Matrix p q ℝ) :
    (P ⊗ₖ Q : Matrix (m × p) (n × q) ℝ).map (fun x : ℝ => (x : ℂ)) =
      ((P.map (fun x : ℝ => (x : ℂ))) ⊗ₖ (Q.map (fun x : ℝ => (x : ℂ))) :
        Matrix (m × p) (n × q) ℂ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kroneckerMap_apply]

private lemma rt8_neg {ι : Type*} (Xc : Matrix ι ι ℂ) : RealQT.stdMap (-Xc) = -RealQT.stdMap Xc := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, rt8_apply, Complex.neg_re, Complex.neg_im]
  ring

/-- The real state attached to a complex bipartite state. -/
private noncomputable def rt8σ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    Matrix ((Fin 2 × ι) × (Fin 2 × κ)) ((Fin 2 × ι) × (Fin 2 × κ)) ℝ :=
  (1 / 4 : ℝ) • (((rt8V ι ⊗ₖ rt8V κ)ᴴ * ρ * (rt8V ι ⊗ₖ rt8V κ)).map Complex.re)

private lemma rt8σ_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (A' : Matrix ι ι ℂ) (B' : Matrix κ κ ℂ) :
    (rt8σ ρ * (RealQT.stdMap A' ⊗ₖ RealQT.stdMap B')).trace = (ρ * (A' ⊗ₖ B')).trace.re := by
  unfold rt8σ
  rw [Matrix.smul_mul, Matrix.trace_smul, rt8_trace_re, rt8_map_kron]
  have hW : (rt8V ι ⊗ₖ rt8V κ) * ((RealQT.stdMap A').map (fun x => (x : ℂ)) ⊗ₖ
      (RealQT.stdMap B').map (fun x => (x : ℂ))) * (rt8V ι ⊗ₖ rt8V κ)ᴴ =
      ((2 : ℂ) * 2) • (A' ⊗ₖ B') := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      rt8_key, rt8_key, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  set W := rt8V ι ⊗ₖ rt8V κ with hWdef
  set Mc := (RealQT.stdMap A').map (fun x => (x : ℂ)) ⊗ₖ
      (RealQT.stdMap B').map (fun x => (x : ℂ)) with hMc
  have htr : (Wᴴ * ρ * W * Mc).trace = (ρ * (W * Mc * Wᴴ)).trace := by
    calc (Wᴴ * ρ * W * Mc).trace = ((Wᴴ * ρ) * (W * Mc)).trace := by
          rw [Matrix.mul_assoc (Wᴴ * ρ)]
      _ = ((W * Mc) * (Wᴴ * ρ)).trace := Matrix.trace_mul_comm _ _
      _ = ((W * Mc * Wᴴ) * ρ).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ * (W * Mc * Wᴴ)).trace := Matrix.trace_mul_comm _ _
  rw [htr, hW, Matrix.mul_smul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_re]
  norm_num
  ring

private lemma rt8σ_posSemidef {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : ρ.PosSemidef) : (rt8σ ρ).PosSemidef := by
  unfold rt8σ
  exact (rt8_re_posSemidef _ (hρ.conjTranspose_mul_mul_same _)).smul (by norm_num)

private lemma rt8_PAB (dA dB : ℕ) :
    PAB dA dB = (1 / 2 : ℝ) • (1 - RealQT.stdMap (Complex.I • (1 : Matrix (Fin dA) (Fin dA) ℂ)) ⊗ₖ
      RealQT.stdMap (Complex.I • (1 : Matrix (Fin dB) (Fin dB) ℂ))) := by
  unfold PAB
  rw [show RealQT.I2 = 1 from rfl, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one, rt8_J, rt8_J]

private lemma rt8_GM {ι : Type*} [Fintype ι] [DecidableEq ι] (A' : Matrix ι ι ℂ) :
    RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) * RealQT.stdMap A' =
      RealQT.stdMap (Complex.I • A') := by
  rw [← rt8_mul, Matrix.smul_mul, Matrix.one_mul]

private lemma rt8_MG {ι : Type*} [Fintype ι] [DecidableEq ι] (A' : Matrix ι ι ℂ) :
    RealQT.stdMap A' * RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) =
      RealQT.stdMap (Complex.I • A') := by
  rw [← rt8_mul, Matrix.mul_smul, Matrix.mul_one]

private lemma rt8_II {ι : Type*} (A' : Matrix ι ι ℂ) :
    RealQT.stdMap (Complex.I • (Complex.I • A')) = -RealQT.stdMap A' := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, rt8_neg]

private lemma rt8_negkron {m n p q : Type*} (P : Matrix m n ℝ) (Q : Matrix p q ℝ) :
    ((-P) ⊗ₖ (-Q) : Matrix (m × p) (n × q) ℝ) = P ⊗ₖ Q := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [Matrix.kroneckerMap_apply]

/-- `P(Γ(A) ⊗ Γ(B))P = ½ (Γ(A) ⊗ Γ(B) − Γ(iA) ⊗ Γ(iB))`. -/
private lemma rt8_rprod {dA dB : ℕ} (A' : Matrix (Fin dA) (Fin dA) ℂ)
    (B' : Matrix (Fin dB) (Fin dB) ℂ) :
    rprodPW (RealQT.stdMap A') (RealQT.stdMap B') =
      (1 / 2 : ℝ) • (RealQT.stdMap A' ⊗ₖ RealQT.stdMap B' -
        RealQT.stdMap (Complex.I • A') ⊗ₖ RealQT.stdMap (Complex.I • B')) := by
  unfold rprodPW
  rw [rt8_PAB]
  set G := RealQT.stdMap (Complex.I • (1 : Matrix (Fin dA) (Fin dA) ℂ)) ⊗ₖ
      RealQT.stdMap (Complex.I • (1 : Matrix (Fin dB) (Fin dB) ℂ)) with hG
  set M := RealQT.stdMap A' ⊗ₖ RealQT.stdMap B' with hM
  set M' := RealQT.stdMap (Complex.I • A') ⊗ₖ RealQT.stdMap (Complex.I • B') with hM'
  have h1 : G * M = M' := by rw [hG, hM, hM', ← Matrix.mul_kronecker_mul, rt8_GM, rt8_GM]
  have h2 : M * G = M' := by rw [hG, hM, hM', ← Matrix.mul_kronecker_mul, rt8_MG, rt8_MG]
  have h3 : M' * G = M := by
    rw [hG, hM, hM', ← Matrix.mul_kronecker_mul, rt8_MG, rt8_MG, rt8_II, rt8_II, rt8_negkron]
  have : (1 - G) * M * (1 - G) = (2 : ℝ) • (M - M') := by
    rw [Matrix.sub_mul, Matrix.one_mul, h1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h2, h3]
    rw [two_smul]
    abel
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [this, smul_smul]
  norm_num

private lemma rt8_trace_rprod {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (A' : Matrix (Fin dA) (Fin dA) ℂ) (B' : Matrix (Fin dB) (Fin dB) ℂ) :
    (rt8σ ρ * rprodPW (RealQT.stdMap A') (RealQT.stdMap B')).trace = (ρ * (A' ⊗ₖ B')).trace.re := by
  rw [rt8_rprod, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, rt8σ_trace,
    rt8σ_trace, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.I_mul_I]
  simp
  ring

private lemma rt8_PAB_eq (dA dB : ℕ) :
    PAB dA dB = rprodPW (RealQT.stdMap (1 : Matrix (Fin dA) (Fin dA) ℂ))
      (RealQT.stdMap (1 : Matrix (Fin dB) (Fin dB) ℂ)) := by
  rw [rt8_rprod, rt8_PAB, rt8_one, rt8_one, Matrix.one_kronecker_one]

private lemma rt8_sum_stdMap {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (E : α → Matrix ι ι ℂ) : ∑ a, RealQT.stdMap (E a) = RealQT.stdMap (∑ a, E a) := by
  let Γ : Matrix ι ι ℂ →+ Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
    { toFun := RealQT.stdMap
      map_zero' := by ext ⟨i, a⟩ ⟨j, b⟩; simp [rt8_apply]
      map_add' := rt8_add }
  exact (map_sum Γ E Finset.univ).symm

private lemma rt8_incl1 (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CTensorC X Y A B ⊆ CRTensorR X Y A B := by
  rintro p ⟨dA, dB, ρ, E, F, hρ, hE, hF, hp⟩
  have htr1 : (ρ * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ))).trace.re
      = 1 := by
    rw [Matrix.one_kronecker_one, Matrix.mul_one, hρ.2, Complex.one_re]
  refine ⟨dA, dB, rt8σ ρ, fun x a => RealQT.stdMap (E x a), fun y b => RealQT.stdMap (F y b),
    ⟨rt8σ_posSemidef ρ hρ.1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have := rt8σ_trace ρ (1 : Matrix (Fin dA) (Fin dA) ℂ) (1 : Matrix (Fin dB) (Fin dB) ℂ)
    rw [rt8_one, rt8_one, Matrix.one_kronecker_one, Matrix.mul_one, htr1] at this
    exact this
  · rw [rt8_PAB_eq, rt8_trace_rprod, htr1]
  · intro x
    refine ⟨fun a => rt8_stdMap_posSemidef _ ((hE x).1 a), ?_⟩
    show ∑ a, RealQT.stdMap (E x a) = 1
    rw [rt8_sum_stdMap, (hE x).2, rt8_one]
  · intro y
    refine ⟨fun b => rt8_stdMap_posSemidef _ ((hF y).1 b), ?_⟩
    show ∑ b, RealQT.stdMap (F y b) = 1
    rw [rt8_sum_stdMap, (hF y).2, rt8_one]
  · intro x y a b
    rw [hp, rt8_trace_rprod]

private lemma rt8_PAB_idem (dA dB : ℕ) : PAB dA dB * PAB dA dB = PAB dA dB := by
  have h := rt8_PAB_eq dA dB
  unfold rprodPW at h
  rw [rt8_one, rt8_one, Matrix.one_kronecker_one, Matrix.mul_one] at h
  exact h.symm

private lemma rt8_Ism {ι : Type*} [DecidableEq ι] :
    (Complex.I • (1 : Matrix ι ι ℂ))ᴴ = -(Complex.I • (1 : Matrix ι ι ℂ)) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I,
    neg_smul]

private lemma rt8_PAB_symm (dA dB : ℕ) : (PAB dA dB)ᴴ = PAB dA dB := by
  rw [rt8_PAB, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial (RealQT.stdMap _), ← rt8_conjTranspose,
    ← rt8_conjTranspose, rt8_Ism, rt8_Ism, rt8_neg, rt8_neg, rt8_negkron, star_trivial]

private lemma rt8_trace_submatrix {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (M : Matrix β β ℝ) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i => M i i)

private lemma rt8_CTensorR_of {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {nA nB : ℕ}
    (eA : α ≃ Fin nA) (eB : β ≃ Fin nB) (p : X → Y → A → B → ℝ) (σ : Matrix (α × β) (α × β) ℝ)
    (E : X → A → Matrix α α ℝ) (F : Y → B → Matrix β β ℝ) (hσ : RealQT.IsDensity σ)
    (hE : ∀ x, RealQT.IsPOVM (E x)) (hF : ∀ y, RealQT.IsPOVM (F y))
    (hp : ∀ x y a b, p x y a b = (σ * (E x a ⊗ₖ F y b)).trace) : p ∈ CTensorR X Y A B := by
  set e : Fin nA × Fin nB ≃ α × β := (eA.prodCongr eB).symm with he
  refine ⟨nA, nB, σ.submatrix e e, fun x a => (E x a).submatrix eA.symm eA.symm,
    fun y b => (F y b).submatrix eB.symm eB.symm, ⟨hσ.1.submatrix _, ?_⟩, ?_, ?_, ?_⟩
  · rw [rt8_trace_submatrix, hσ.2]
  · intro x
    refine ⟨fun a => ((hE x).1 a).submatrix _, ?_⟩
    ext i j
    have h := congrFun (congrFun (hE x).2 (eA.symm i)) (eA.symm j)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eA.symm.injective.eq_iff]
  · intro y
    refine ⟨fun b => ((hF y).1 b).submatrix _, ?_⟩
    ext i j
    have h := congrFun (congrFun (hF y).2 (eB.symm i)) (eB.symm j)
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.submatrix_apply]
    rw [h]
    simp [Matrix.one_apply, eB.symm.injective.eq_iff]
  · intro x y a b
    rw [hp]
    have hk : ((E x a).submatrix eA.symm eA.symm ⊗ₖ (F y b).submatrix eB.symm eB.symm) =
        (E x a ⊗ₖ F y b).submatrix e e := rfl
    show (σ * (E x a ⊗ₖ F y b)).trace = (σ.submatrix e e *
      ((E x a).submatrix eA.symm eA.symm ⊗ₖ (F y b).submatrix eB.symm eB.symm)).trace
    rw [hk, Matrix.submatrix_mul_equiv, rt8_trace_submatrix]

private lemma rt8_incl2 (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CRTensorR X Y A B ⊆ CTensorR X Y A B := by
  rintro p ⟨dA, dB, σ, E, F, hσ, hσP, hE, hF, hp⟩
  have hPP := rt8_PAB_idem dA dB
  have hPs := rt8_PAB_symm dA dB
  refine rt8_CTensorR_of finProdFinEquiv finProdFinEquiv p (PAB dA dB * σ * PAB dA dB) E F
    ⟨?_, ?_⟩ hE hF ?_
  · have := hσ.1.conjTranspose_mul_mul_same (PAB dA dB)
    rwa [hPs] at this
  · calc (PAB dA dB * σ * PAB dA dB).trace = (PAB dA dB * (PAB dA dB * σ)).trace :=
          Matrix.trace_mul_comm _ _
      _ = (PAB dA dB * σ).trace := by rw [← Matrix.mul_assoc, hPP]
      _ = (σ * PAB dA dB).trace := Matrix.trace_mul_comm _ _
      _ = 1 := hσP
  · intro x y a b
    rw [hp]
    unfold rprodPW
    calc (σ * (PAB dA dB * (E x a ⊗ₖ F y b) * PAB dA dB)).trace
        = ((σ * (PAB dA dB * (E x a ⊗ₖ F y b))) * PAB dA dB).trace := by
          simp only [Matrix.mul_assoc]
      _ = (PAB dA dB * (σ * (PAB dA dB * (E x a ⊗ₖ F y b)))).trace := Matrix.trace_mul_comm _ _
      _ = (PAB dA dB * σ * PAB dA dB * (E x a ⊗ₖ F y b)).trace := by simp only [Matrix.mul_assoc]

private lemma rt8_ofReal_posSemidef {n : Type*} [Fintype n] (S : Matrix n n ℝ)
    (hS : S.PosSemidef) : (S.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  have hsym : ∀ i j, S i j = S j i := fun i j => by
    have := congrFun (congrFun hS.1 i) j
    simpa [Matrix.conjTranspose_apply] using this.symm
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hsym i j]
  · intro z
    have hu := hS.dotProduct_mulVec_nonneg (fun i => (z i).re)
    have hv := hS.dotProduct_mulVec_nonneg (fun i => (z i).im)
    have hre : (star z ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ z)).re =
        star (fun i => (z i).re) ⬝ᵥ (S *ᵥ fun i => (z i).re) +
        star (fun i => (z i).im) ⬝ᵥ (S *ᵥ fun i => (z i).im) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Complex.re_sum,
        Matrix.map_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have him : (star z ⬝ᵥ (S.map (fun x : ℝ => (x : ℂ)) *ᵥ z)).im = 0 := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.im_sum, Matrix.map_apply,
        Finset.mul_sum]
      have hterm : ∀ i j, (star (z i) * ((S i j : ℂ) * z j)).im =
          S i j * ((z i).re * (z j).im) - S i j * ((z i).im * (z j).re) := by
        intro i j
        simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      simp only [hterm, Finset.sum_sub_distrib]
      have hswap : ∑ i, ∑ j, S i j * ((z i).im * (z j).re) =
          ∑ i, ∑ j, S i j * ((z i).re * (z j).im) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hsym j i]
        ring
      rw [hswap, sub_self]
    rw [Complex.nonneg_iff]
    exact ⟨by rw [hre]; linarith, by rw [him]⟩

private lemma rt8_trace_ofReal {n : Type*} [Fintype n] (S : Matrix n n ℝ) :
    (S.map (fun x : ℝ => (x : ℂ))).trace = (S.trace : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Complex.ofReal_sum]

private lemma rt8_map_mul {m n : Type*} [Fintype n] (S : Matrix m n ℝ) (T : Matrix n m ℝ) :
    (S * T).map (fun x : ℝ => (x : ℂ)) =
      S.map (fun x : ℝ => (x : ℂ)) * T.map (fun x : ℝ => (x : ℂ)) := by
  ext i j
  simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma rt8_incl3 (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CTensorR X Y A B ⊆ CTensorC X Y A B := by
  rintro p ⟨dA, dB, σ, E, F, hσ, hE, hF, hp⟩
  refine ⟨dA, dB, σ.map (fun x : ℝ => (x : ℂ)), fun x a => (E x a).map (fun x : ℝ => (x : ℂ)),
    fun y b => (F y b).map (fun x : ℝ => (x : ℂ)), ⟨rt8_ofReal_posSemidef σ hσ.1, ?_⟩, ?_, ?_, ?_⟩
  · rw [rt8_trace_ofReal, hσ.2, Complex.ofReal_one]
  · intro x
    refine ⟨fun a => rt8_ofReal_posSemidef _ ((hE x).1 a), ?_⟩
    ext i j
    have h := congrFun (congrFun (hE x).2 i) j
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.map_apply]
    rw [← Complex.ofReal_sum, h]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  · intro y
    refine ⟨fun b => rt8_ofReal_posSemidef _ ((hF y).1 b), ?_⟩
    ext i j
    have h := congrFun (congrFun (hF y).2 i) j
    rw [Matrix.sum_apply] at h ⊢
    simp only [Matrix.map_apply]
    rw [← Complex.ofReal_sum, h]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  · intro x y a b
    rw [hp]
    show (σ * (E x a ⊗ₖ F y b)).trace = (σ.map (fun x : ℝ => (x : ℂ)) *
      ((E x a).map (fun x : ℝ => (x : ℂ)) ⊗ₖ (F y b).map (fun x : ℝ => (x : ℂ)))).trace.re
    rw [← rt8_map_kron, ← rt8_map_mul, rt8_trace_ofReal, Complex.ofReal_re]

theorem solution (X Y A B : Type*) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] :
    CTensorC X Y A B = CRTensorR X Y A B ∧ CTensorC X Y A B = CTensorR X Y A B := by
  have h1 := rt8_incl1 X Y A B
  have h2 := rt8_incl2 X Y A B
  have h3 := rt8_incl3 X Y A B
  exact ⟨Set.Subset.antisymm h1 (h2.trans h3), Set.Subset.antisymm (h1.trans h2) h3⟩
