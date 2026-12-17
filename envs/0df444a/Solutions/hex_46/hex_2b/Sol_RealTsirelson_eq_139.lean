-- Prove2me | solution 1 for RealTsirelson.eq_139
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:30:47.441679+00:00
-- url     : https://prove2.me/submissions/eb7813de-c8cf-474f-8efa-644b8ecb9b04

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT
import Theorems.hex_12.hex_d5.Thm_RealTsirelson_theorem_17

open scoped Kronecker Matrix ComplexOrder

open RealTsirelson

private lemma rt139_apply {ι : Type*} (A : Matrix ι ι ℂ) (i j : Fin 2) (a b : ι) :
    RealQT.stdMap A (i, a) (j, b) = RealQT.I2 i j * (A a b).re + RealQT.J2 i j * (A a b).im := by
  simp [RealQT.stdMap, Matrix.kroneckerMap_apply]

private lemma rt139_00 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (0, a) (0, b) = (A a b).re := by
  simp [rt139_apply, RealQT.I2, RealQT.J2]

private lemma rt139_10 {ι : Type*} (A : Matrix ι ι ℂ) (a b : ι) :
    RealQT.stdMap A (1, a) (0, b) = (A a b).im := by
  simp [rt139_apply, RealQT.I2, RealQT.J2]

private lemma rt139_add {ι : Type*} (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X + Y) = RealQT.stdMap X + RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, rt139_apply, Complex.add_re, Complex.add_im]
  ring

private lemma rt139_smul {ι : Type*} (c : ℝ) (X : Matrix ι ι ℂ) :
    RealQT.stdMap ((c : ℂ) • X) = c • RealQT.stdMap X := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.smul_apply, rt139_apply, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  ring

private lemma rt139_mul {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    RealQT.stdMap (X * Y) = RealQT.stdMap X * RealQT.stdMap Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, rt139_apply, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im]
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    simp [RealQT.I2, RealQT.J2, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib] <;> ring_nf

private lemma rt139_one {ι : Type*} [DecidableEq ι] :
    RealQT.stdMap (1 : Matrix ι ι ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt139_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]
  · have : ((i, a) : Fin 2 × ι) ≠ (j, b) := fun h => hab (Prod.ext_iff.mp h).2
    simp [Matrix.one_apply_ne hab, Matrix.one_apply_ne this]

private lemma rt139_conjTranspose {ι : Type*} (X : Matrix ι ι ℂ) :
    RealQT.stdMap Xᴴ = (RealQT.stdMap X)ᵀ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.transpose_apply, rt139_apply, rt139_apply, Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [RealQT.I2, RealQT.J2]

private lemma rt139_injective {ι : Type*} : Function.Injective (RealQT.stdMap (ι := ι)) := by
  intro X Y h
  ext a b
  apply Complex.ext
  · have := congrFun (congrFun h (0, a)) (0, b)
    simpa [rt139_00] using this
  · have := congrFun (congrFun h (1, a)) (0, b)
    simpa [rt139_10] using this

private lemma rt139_J {ι : Type*} [DecidableEq ι] :
    RealQT.J2 ⊗ₖ (1 : Matrix ι ι ℝ) = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [rt139_apply]
  by_cases hab : a = b
  · subst hab
    simp [Matrix.kroneckerMap_apply]
  · simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

private lemma rt139_neg {ι : Type*} (Xc : Matrix ι ι ℂ) : RealQT.stdMap (-Xc) = -RealQT.stdMap Xc := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.neg_apply, rt139_apply, Complex.neg_re, Complex.neg_im]
  ring

private lemma rt139_Jd {ι : Type*} [DecidableEq ι] :
    Jd ι = RealQT.stdMap (Complex.I • (1 : Matrix ι ι ℂ)) := rt139_J

private lemma rt139_Jcomm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Jd ι * RealQT.stdMap M = RealQT.stdMap M * Jd ι := by
  rw [rt139_Jd, ← rt139_mul, ← rt139_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one]

private lemma rt139_JdT {ι : Type*} [Fintype ι] [DecidableEq ι] : (Jd ι)ᵀ = -Jd ι := by
  rw [rt139_Jd, ← rt139_conjTranspose, ← rt139_neg, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul]

private lemma rt139_JdJd {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι * Jd ι = -1 := by
  rw [rt139_Jd, ← rt139_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, Complex.I_mul_I,
    neg_one_smul, rt139_neg, rt139_one]

private lemma rt139_JdTJd {ι : Type*} [Fintype ι] [DecidableEq ι] : (Jd ι)ᵀ * Jd ι = 1 := by
  rw [rt139_JdT, neg_mul, rt139_JdJd, neg_neg]

private lemma rt139_JdJdT {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι * (Jd ι)ᵀ = 1 := by
  rw [rt139_JdT, mul_neg, rt139_JdJd, neg_neg]

private lemma rt139_Jd4 {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq, rt139_JdJd, neg_one_mul, neg_neg]

private lemma rt139_Jd3 {ι : Type*} [Fintype ι] [DecidableEq ι] : Jd ι ^ 3 = (Jd ι)ᵀ := by
  rw [pow_succ, sq, rt139_JdJd, neg_one_mul, rt139_JdT]

private lemma rt139_Jpow_val {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ZMod 4) :
    Jd ι ^ (a + b).val = Jd ι ^ a.val * Jd ι ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4, pow_add, pow_mul, rt139_Jd4, one_pow,
    mul_one]

private lemma rt139_orth_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (g₁ g₂ : G) :
    orthRep U (g₁ * g₂) = orthRep U g₁ * orthRep U g₂ := by
  rw [orthRep, orthRep, orthRep, map_mul, Matrix.UnitaryGroup.mul_val, rt139_mul]

private lemma rt139_orth_one {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) : orthRep U 1 = 1 := by
  rw [orthRep, map_one, Matrix.UnitaryGroup.one_val, rt139_one]

private lemma rt139_orth_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (g : G) : orthRep U g⁻¹ = (orthRep U g)ᵀ := by
  rw [orthRep, orthRep, map_inv, Matrix.UnitaryGroup.inv_val, ← rt139_conjTranspose]
  rfl

private lemma rt139_orthTO {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (g : G) : (orthRep U g)ᵀ * orthRep U g = 1 := by
  rw [← rt139_orth_inv, ← rt139_orth_mul, inv_mul_cancel, rt139_orth_one]

private lemma rt139_orthOT {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (g : G) : orthRep U g * (orthRep U g)ᵀ = 1 := by
  rw [← rt139_orth_inv, ← rt139_orth_mul, mul_inv_cancel, rt139_orth_one]

private lemma rt139_Jpow_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (g : G) (n : ℕ) :
    Jd ι ^ n * orthRep U g = orthRep U g * Jd ι ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : Jd ι * orthRep U g = orthRep U g * Jd ι := rt139_Jcomm _
    rw [pow_succ, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

private lemma rt139_JpowT {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Jd ι ^ n * (Jd ι ^ n)ᵀ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Jd ι),
      rt139_JdJdT, Matrix.one_mul, ih]

private lemma rt139_JpowT' {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) :
    (Jd ι ^ n)ᵀ * Jd ι ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Jd ι),
      rt139_JdTJd, Matrix.one_mul, ih]

private lemma rt139_c4G_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (h₁ h₂ : Multiplicative (ZMod 4) × G) :
    c4G U (h₁ * h₂) = c4G U h₁ * c4G U h₂ := by
  simp only [c4G, Prod.fst_mul, Prod.snd_mul, toAdd_mul]
  rw [rt139_Jpow_val, rt139_orth_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (orthRep U h₁.2), ← rt139_Jpow_comm U h₁.2]
  simp only [Matrix.mul_assoc]

private lemma rt139_c4G_one {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) : c4G U 1 = 1 := by
  simp [c4G, rt139_orth_one]

private lemma rt139_c4G_T {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (h : Multiplicative (ZMod 4) × G) :
    c4G U h * (c4G U h)ᵀ = 1 := by
  simp only [c4G]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (orthRep U h.2), rt139_orthOT,
    Matrix.one_mul, rt139_JpowT]

private lemma rt139_c4G_T' {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (h : Multiplicative (ZMod 4) × G) :
    (c4G U h)ᵀ * c4G U h = 1 := by
  simp only [c4G]
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Jd ι ^ _), rt139_JpowT',
    Matrix.one_mul, rt139_orthTO]

private lemma rt139_c4G_g {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (g : G) : c4G U (1, g) = orthRep U g := by
  simp [c4G]

private lemma rt139_c4G_J {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) : c4G U (Multiplicative.ofAdd 1, 1) = Jd ι := by
  simp only [c4G, toAdd_ofAdd, rt139_orth_one, Matrix.mul_one]
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]

private lemma rt139_c4G_J3 {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) : c4G U (Multiplicative.ofAdd 3, 1) = (Jd ι)ᵀ := by
  simp only [c4G, toAdd_ofAdd, rt139_orth_one, Matrix.mul_one]
  rw [show (3 : ZMod 4).val = 3 from rfl, rt139_Jd3]

/-- Invariance under `J_d` propagates to its powers. -/
private lemma rt139_Jpow_fix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) (h : Jd ι * σ * (Jd ι)ᵀ = σ) (n : ℕ) :
    Jd ι ^ n * σ * (Jd ι ^ n)ᵀ = σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.transpose_mul]
    calc Jd ι ^ n * Jd ι * σ * ((Jd ι)ᵀ * (Jd ι ^ n)ᵀ)
        = Jd ι ^ n * (Jd ι * σ * (Jd ι)ᵀ) * (Jd ι ^ n)ᵀ := by simp only [Matrix.mul_assoc]
      _ = σ := by rw [h, ih]

/-- `σ` is `C₄ × G`-invariant iff it is in `𝔄^{G,J}_ℝ`. -/
private lemma rt139_fix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) (σ : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :
    σ ∈ fixedR U ↔ ∀ h, c4G U h * σ * (c4G U h)ᵀ = σ := by
  constructor
  · rintro ⟨hg, hJ⟩ h
    simp only [c4G]
    rw [Matrix.transpose_mul]
    calc Jd ι ^ (Multiplicative.toAdd h.1).val * orthRep U h.2 * σ *
          ((orthRep U h.2)ᵀ * (Jd ι ^ (Multiplicative.toAdd h.1).val)ᵀ)
        = Jd ι ^ (Multiplicative.toAdd h.1).val * (orthRep U h.2 * σ * (orthRep U h.2)ᵀ) *
          (Jd ι ^ (Multiplicative.toAdd h.1).val)ᵀ := by simp only [Matrix.mul_assoc]
      _ = σ := by rw [hg, rt139_Jpow_fix σ hJ]
  · intro h
    refine ⟨fun g => ?_, ?_⟩
    · have := h (1, g)
      rwa [rt139_c4G_g] at this
    · have := h (Multiplicative.ofAdd 1, 1)
      rwa [rt139_c4G_J] at this

private lemma rt139_symm {n : Type*} [Fintype n] (σ : Matrix n n ℝ) (h : σ.PosSemidef) :
    σᵀ = σ := by
  have := h.1
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this

private lemma rt139_SR {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) : SR U = StRinv (c4G U) := by
  ext σ
  constructor
  · rintro ⟨hfix, -, hpsd, htr⟩
    exact ⟨⟨hpsd, htr⟩, (rt139_fix_iff U σ).mp hfix⟩
  · rintro ⟨⟨hpsd, htr⟩, hinv⟩
    exact ⟨(rt139_fix_iff U σ).mpr hinv, rt139_symm σ hpsd, hpsd, htr⟩

private lemma rt139_ER {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Type*} [Group G]
    (U : G →* Matrix.unitaryGroup ι ℂ) : ER U = EffRinv (c4G U) := by
  ext F
  constructor
  · rintro ⟨hfix, -, hpsd, h1⟩
    exact ⟨⟨hpsd, h1⟩, (rt139_fix_iff U F).mp hfix⟩
  · rintro ⟨⟨hpsd, h1⟩, hinv⟩
    exact ⟨(rt139_fix_iff U F).mpr hinv, rt139_symm F hpsd, hpsd, h1⟩

/-- `Hom^{G,J}_ℝ` is exactly `C₄ × G`-equivariance. -/
private lemma rt139_hom_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ)
    (Φt : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ) :
    Φt ∈ HomR UA UB ↔
      ∀ h X, Φt (c4G UA h * X * (c4G UA h)ᵀ) = c4G UB h * Φt X * (c4G UB h)ᵀ := by
  constructor
  · rintro ⟨hO, hJ⟩
    -- equivariance under `O(g)` and under `J_d`
    have hO' : ∀ g X, Φt (orthRep UA g * X * (orthRep UA g)ᵀ) =
        orthRep UB g * Φt X * (orthRep UB g)ᵀ := by
      intro g X
      have := hO g (orthRep UA g * X * (orthRep UA g)ᵀ)
      have e : (orthRep UA g)ᵀ * (orthRep UA g * X * (orthRep UA g)ᵀ) * orthRep UA g = X := by
        simp only [← Matrix.mul_assoc]
        rw [rt139_orthTO, Matrix.one_mul, Matrix.mul_assoc, rt139_orthTO, Matrix.mul_one]
      rw [e] at this
      exact this.symm
    have hJ' : ∀ X, Φt (Jd ι * X * (Jd ι)ᵀ) = Jd κ * Φt X * (Jd κ)ᵀ := by
      intro X
      have := hJ (Jd ι * X * (Jd ι)ᵀ)
      have e : (Jd ι)ᵀ * (Jd ι * X * (Jd ι)ᵀ) * Jd ι = X := by
        simp only [← Matrix.mul_assoc]
        rw [rt139_JdTJd, Matrix.one_mul, Matrix.mul_assoc, rt139_JdTJd, Matrix.mul_one]
      rw [e] at this
      exact this.symm
    have hJn : ∀ (n : ℕ) X, Φt (Jd ι ^ n * X * (Jd ι ^ n)ᵀ) = Jd κ ^ n * Φt X * (Jd κ ^ n)ᵀ := by
      intro n
      induction n with
      | zero => intro X; simp
      | succ n ih =>
        intro X
        rw [pow_succ, pow_succ, Matrix.transpose_mul, Matrix.transpose_mul]
        have e1 : Jd ι ^ n * Jd ι * X * ((Jd ι)ᵀ * (Jd ι ^ n)ᵀ) =
            Jd ι ^ n * (Jd ι * X * (Jd ι)ᵀ) * (Jd ι ^ n)ᵀ := by simp only [Matrix.mul_assoc]
        have e2 : Jd κ ^ n * Jd κ * Φt X * ((Jd κ)ᵀ * (Jd κ ^ n)ᵀ) =
            Jd κ ^ n * (Jd κ * Φt X * (Jd κ)ᵀ) * (Jd κ ^ n)ᵀ := by simp only [Matrix.mul_assoc]
        rw [e1, e2, ih, hJ']
    intro h X
    simp only [c4G]
    rw [Matrix.transpose_mul, Matrix.transpose_mul]
    have e1 : Jd ι ^ (Multiplicative.toAdd h.1).val * orthRep UA h.2 * X *
        ((orthRep UA h.2)ᵀ * (Jd ι ^ (Multiplicative.toAdd h.1).val)ᵀ) =
        Jd ι ^ (Multiplicative.toAdd h.1).val * (orthRep UA h.2 * X * (orthRep UA h.2)ᵀ) *
        (Jd ι ^ (Multiplicative.toAdd h.1).val)ᵀ := by simp only [Matrix.mul_assoc]
    have e2 : Jd κ ^ (Multiplicative.toAdd h.1).val * orthRep UB h.2 * Φt X *
        ((orthRep UB h.2)ᵀ * (Jd κ ^ (Multiplicative.toAdd h.1).val)ᵀ) =
        Jd κ ^ (Multiplicative.toAdd h.1).val * (orthRep UB h.2 * Φt X * (orthRep UB h.2)ᵀ) *
        (Jd κ ^ (Multiplicative.toAdd h.1).val)ᵀ := by simp only [Matrix.mul_assoc]
    rw [e1, e2, hJn, hO']
  · intro h
    refine ⟨fun g X => ?_, fun X => ?_⟩
    · have := h (1, g⁻¹) X
      rw [rt139_c4G_g, rt139_c4G_g, rt139_orth_inv, rt139_orth_inv, Matrix.transpose_transpose,
        Matrix.transpose_transpose] at this
      rw [this]
      simp only [← Matrix.mul_assoc]
      rw [rt139_orthOT, Matrix.one_mul, Matrix.mul_assoc, rt139_orthOT, Matrix.mul_one]
    · have := h (Multiplicative.ofAdd 3, 1) X
      rw [rt139_c4G_J3, rt139_c4G_J3, Matrix.transpose_transpose,
        Matrix.transpose_transpose] at this
      rw [this]
      simp only [← Matrix.mul_assoc]
      rw [rt139_JdJdT, Matrix.one_mul, Matrix.mul_assoc, rt139_JdJdT, Matrix.mul_one]

private lemma rt139_CR {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) : CR UA UB = ChanRinv (c4G UA) (c4G UB) := by
  ext Φt
  constructor
  · rintro ⟨hhom, hcptp⟩
    exact ⟨hcptp, (rt139_hom_iff UA UB Φt).mp hhom⟩
  · rintro ⟨hcptp, heqv⟩
    exact ⟨(rt139_hom_iff UA UB Φt).mpr heqv, hcptp⟩

private lemma rt139_main {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) :
    Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StInv UA) (StRinv (c4G UA)) ∧
      Set.BijOn RealQT.stdMap (EffInv UA) (EffRinv (c4G UA)) ∧
      (∀ Φ ∈ ChanInv UA UB, ∃ Φt ∈ ChanRinv (c4G UA) (c4G UB), Realifies Φt Φ) ∧
      (∀ Φt ∈ ChanRinv (c4G UA) (c4G UB), IsJLinear Φt →
        ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, Φ ∈ ChanInv UA UB ∧ Realifies Φt Φ) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := theorem_17 UA UB
  rw [← rt139_SR, ← rt139_ER, ← rt139_CR]
  exact ⟨h1, h2, h3, h4⟩

/-- **Equations (139a)–(139b)** (Section 4.1.4, arXiv:2610.06767v1, p. 30; channel part corrected).
Let `U_A`, `U_B` be unitary representations of a group `G`.
(a) `(k, g) ↦ J_d^k Γ(U(g))` is an orthogonal representation of `C₄ × G`;
(b) `S^{G,J}_ℝ` and `E^{G,J}_ℝ` are exactly the states and effects of RQT invariant under it, so
`½Γ` and `Γ` are bijections from the `G`-invariant QT states and effects onto the states and
effects of the `C₄ × G`-superselected RQT (`QT^inv_G ≅ RQT^inv_{C₄×G}`, (139b));
(c) channels: every `G`-equivariant QT channel is realified by a `C₄ × G`-equivariant real
channel, and every `J`-linear `C₄ × G`-equivariant real channel realifies exactly one
`G`-equivariant QT channel;
(d) for the trivial symmetry (`QT ≅ RQT^inv_{C₄}`, (139a)): `½Γ` and `Γ` are bijections from all
QT states and effects onto the `C₄`-invariant RQT states and effects, every QT channel is
realified by a `C₄`-equivariant real channel, and every `J`-linear `C₄`-equivariant real channel
realifies exactly one QT channel. -/
private lemma rt139_c4_triv {n : Type*} [Fintype n] [DecidableEq n]
    (k : Multiplicative (ZMod 4)) (u : PUnit) :
    c4G (1 : PUnit →* Matrix.unitaryGroup n ℂ) (k, u) = c4 n k := by
  simp only [c4G, c4, orthRep, MonoidHom.one_apply, Matrix.UnitaryGroup.one_val, rt139_one,
    Matrix.mul_one]

private lemma rt139_StR_triv {n : Type*} [Fintype n] [DecidableEq n] :
    StRinv (c4G (1 : PUnit →* Matrix.unitaryGroup n ℂ)) = StRinv (c4 n) := by
  ext σ
  simp only [StRinv, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, H⟩
    refine ⟨hd, fun k => ?_⟩
    have := H (k, PUnit.unit)
    rwa [rt139_c4_triv] at this
  · rintro ⟨hd, H⟩
    refine ⟨hd, fun ⟨k, u⟩ => ?_⟩
    rw [rt139_c4_triv]
    exact H k

private lemma rt139_EffR_triv {n : Type*} [Fintype n] [DecidableEq n] :
    EffRinv (c4G (1 : PUnit →* Matrix.unitaryGroup n ℂ)) = EffRinv (c4 n) := by
  ext σ
  simp only [EffRinv, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, H⟩
    refine ⟨hd, fun k => ?_⟩
    have := H (k, PUnit.unit)
    rwa [rt139_c4_triv] at this
  · rintro ⟨hd, H⟩
    refine ⟨hd, fun ⟨k, u⟩ => ?_⟩
    rw [rt139_c4_triv]
    exact H k

private lemma rt139_ChR_triv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    ChanRinv (c4G (1 : PUnit →* Matrix.unitaryGroup ι ℂ))
      (c4G (1 : PUnit →* Matrix.unitaryGroup κ ℂ)) = ChanRinv (c4 ι) (c4 κ) := by
  ext Φt
  simp only [ChanRinv, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, H⟩
    refine ⟨hc, fun k X => ?_⟩
    have := H (k, PUnit.unit) X
    rwa [rt139_c4_triv, rt139_c4_triv] at this
  · rintro ⟨hc, H⟩
    refine ⟨hc, fun ⟨k, u⟩ X => ?_⟩
    rw [rt139_c4_triv, rt139_c4_triv]
    exact H k X

private lemma rt139_St_triv {n : Type*} [Fintype n] [DecidableEq n] :
    StInv (1 : PUnit →* Matrix.unitaryGroup n ℂ) = {ρ : Matrix n n ℂ | RealQT.IsDensity ρ} := by
  ext ρ
  simp [StInv, fixedC, MonoidHom.one_apply, Matrix.UnitaryGroup.one_val]

private lemma rt139_Eff_triv {n : Type*} [Fintype n] [DecidableEq n] :
    EffInv (1 : PUnit →* Matrix.unitaryGroup n ℂ) = {E : Matrix n n ℂ | RealQT.IsEffect E} := by
  ext ρ
  simp [EffInv, fixedC, MonoidHom.one_apply, Matrix.UnitaryGroup.one_val]

private lemma rt139_ChI_triv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] :
    ChanInv (1 : PUnit →* Matrix.unitaryGroup ι ℂ) (1 : PUnit →* Matrix.unitaryGroup κ ℂ) =
      {Φ : Matrix ι ι ℂ → Matrix κ κ ℂ | RealQT.IsCPTP Φ} := by
  ext Φ
  simp [ChanInv, MonoidHom.one_apply, Matrix.UnitaryGroup.one_val]

theorem solution {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) :
    (∃ O : Multiplicative (ZMod 4) × G →* Matrix.orthogonalGroup (Fin 2 × ι) ℝ,
        ∀ h, (O h : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) = c4G UA h) ∧
      SR UA = StRinv (c4G UA) ∧ ER UA = EffRinv (c4G UA) ∧
      Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StInv UA) (StRinv (c4G UA)) ∧
      Set.BijOn RealQT.stdMap (EffInv UA) (EffRinv (c4G UA)) ∧
      (∀ Φ ∈ ChanInv UA UB, ∃ Φt ∈ ChanRinv (c4G UA) (c4G UB), Realifies Φt Φ) ∧
      (∀ Φt ∈ ChanRinv (c4G UA) (c4G UB), IsJLinear Φt →
        ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, Φ ∈ ChanInv UA UB ∧ Realifies Φt Φ) ∧
      Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ)
        {ρ : Matrix ι ι ℂ | RealQT.IsDensity ρ} (StRinv (c4 ι)) ∧
      Set.BijOn RealQT.stdMap {E : Matrix ι ι ℂ | RealQT.IsEffect E} (EffRinv (c4 ι)) ∧
      (∀ Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, RealQT.IsCPTP Φ →
        ∃ Φt ∈ ChanRinv (c4 ι) (c4 κ), Realifies Φt Φ) ∧
      ∀ Φt ∈ ChanRinv (c4 ι) (c4 κ), IsJLinear Φt →
        ∃! Φ : Matrix ι ι ℂ → Matrix κ κ ℂ, RealQT.IsCPTP Φ ∧ Realifies Φt Φ := by
  obtain ⟨m1, m2, m3, m4⟩ := rt139_main UA UB
  obtain ⟨t1, t2, t3, t4⟩ := rt139_main (1 : Unit →* Matrix.unitaryGroup ι ℂ)
    (1 : Unit →* Matrix.unitaryGroup κ ℂ)
  rw [rt139_St_triv, rt139_StR_triv] at t1
  rw [rt139_Eff_triv, rt139_EffR_triv] at t2
  rw [rt139_ChI_triv, rt139_ChR_triv] at t3 t4
  let O : Multiplicative (ZMod 4) × G →* Matrix.orthogonalGroup (Fin 2 × ι) ℝ :=
    { toFun := fun h => ⟨c4G UA h, (Matrix.mem_orthogonalGroup_iff _ _).mpr (rt139_c4G_T UA h)⟩
      map_one' := Subtype.ext (rt139_c4G_one UA)
      map_mul' := fun h₁ h₂ => Subtype.ext (rt139_c4G_mul UA h₁ h₂) }
  exact ⟨⟨O, fun h => rfl⟩, rt139_SR UA, rt139_ER UA, m1, m2, m3, m4, t1, t2, t3, t4⟩
