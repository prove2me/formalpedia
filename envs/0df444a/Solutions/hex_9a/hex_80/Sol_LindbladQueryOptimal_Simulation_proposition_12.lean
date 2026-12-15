-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.proposition_12
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:16:53.698188+00:00
-- url     : https://prove2.me/submissions/d73a0efa-d5ec-4d3c-ba5f-beb4a179f3d2

import Definitions.hex_2c.hex_0c.Def_LindbladQueryOptimal_Simulation_Local

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open LindbladQueryOptimal.Simulation ComplexOrder

attribute [local instance] Classical.propDecidable Classical.decEq

lemma p12_unit {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (A : Matrix b a ℂ) :
    (1 + Aᴴ * A) * (1 + Aᴴ * A)⁻¹ = 1 ∧ (1 + Aᴴ * A)⁻¹ * (1 + Aᴴ * A) = 1 := by
  have h : (1 + Aᴴ * A).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

lemma p12_inj0 {a b : Type} [DecidableEq a] :
    (inj0 : Matrix (Sum a b) a ℂ) = Matrix.fromRows 1 0 := by
  ext (x|x) y <;> simp [inj0, Matrix.one_apply]

lemma p12_inj1 {a b : Type} [DecidableEq b] :
    (inj1 : Matrix (Sum a b) b ℂ) = Matrix.fromRows 0 1 := by
  ext (x|x) y <;> simp [inj1, Matrix.one_apply]

lemma p12_nu (δ : ℝ) (_h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    nu δ = δ / (1 + Real.sqrt (1-δ))^2 ∧
    Real.sqrt (nu δ) = Real.sqrt δ / (1 + Real.sqrt (1-δ)) := by
  have hs := Real.sqrt_nonneg (1-δ)
  have hss : Real.sqrt (1-δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have e : nu δ = δ / (1 + Real.sqrt (1-δ))^2 := by
    unfold nu; field_simp; nlinarith
  refine ⟨e, ?_⟩
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]

lemma p12_dil {a b : Type} [Fintype a] [Fintype b] (c : ℂ) (L : Matrix b a ℂ) :
    c • dilation L = Matrix.fromBlocks 0 (c • Lᴴ) (c • L) 0 := by
  simp [dilation, Matrix.fromBlocks_smul]

lemma p12_M {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ℓ : Matrix b a ℂ) :
    (1 + Complex.I • dilation ℓ)⁻¹ * (Matrix.fromRows (1 : Matrix a a ℂ) (0 : Matrix b a ℂ)) =
      Matrix.fromRows ((1 + ℓᴴ * ℓ)⁻¹) ((-Complex.I) • (ℓ * (1 + ℓᴴ * ℓ)⁻¹)) := by
  obtain ⟨h1, h1'⟩ := p12_unit ℓ
  obtain ⟨h2, h2'⟩ := p12_unit ℓᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h2 h2'
  set W1 := (1 + ℓᴴ * ℓ)⁻¹
  set W2 := (1 + ℓ * ℓᴴ)⁻¹
  have hM : 1 + Complex.I • dilation ℓ =
      Matrix.fromBlocks 1 (Complex.I • ℓᴴ) (Complex.I • ℓ) 1 := by
    rw [p12_dil, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]; simp
  have hMQ : (1 + Complex.I • dilation ℓ) *
      Matrix.fromBlocks W1 ((-Complex.I) • (ℓᴴ * W2)) ((-Complex.I) • (ℓ * W1)) W2 = 1 := by
    rw [hM, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I]; ring, one_smul]
      conv_rhs => rw [← h1]
      rw [Matrix.add_mul, Matrix.one_mul]
    · rw [Matrix.one_mul, Matrix.smul_mul, neg_smul, neg_add_cancel]
    · simp [Matrix.mul_smul, Matrix.smul_mul]
    · rw [one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I]; ring, one_smul]
      conv_rhs => rw [← h2]
      rw [Matrix.add_mul, Matrix.one_mul, add_comm]
  rw [Matrix.inv_eq_right_inv hMQ]
  rw [Matrix.fromBlocks_mul_fromRows]
  simp

lemma p12_fromRows_add {m1 m2 n : Type} (A1 B1 : Matrix m1 n ℂ) (A2 B2 : Matrix m2 n ℂ) :
    Matrix.fromRows A1 A2 + Matrix.fromRows B1 B2 = Matrix.fromRows (A1 + B1) (A2 + B2) := by
  ext (i|i) j <;> simp

theorem p12_main {a b e : Type} [Fintype a] [Fintype b] [Fintype e]
    [DecidableEq a] [DecidableEq b] [DecidableEq e]
    (L : Matrix b a ℂ) (α : ℝ) (O : Op e) (Bin : Matrix e a ℂ) (Bout : Matrix e b ℂ)
    (hA : exactAccess L α O Bin Bout) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    rotation Bin Bout δ *
      Matrix.fromRows (Matrix.fromRows (1 : Op a) (0 : Matrix b a ℂ))
        (oracleLift O * catalyst L α δ O Bin Bout) =
      Matrix.fromRows (Matrix.fromRows (K0 L α δ) (K1 L α δ))
        (catalyst L α δ O Bin Bout) := by
  obtain ⟨hα, ⟨hO1, hO2⟩, hBin, hBout, hL⟩ := hA
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Boutᴴ * O * Bin := ⟨_, rfl⟩
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hLeq : L = (α : ℂ) • ℓ := by
    rw [hℓ, hL, smul_smul, mul_inv_cancel₀ hα0, one_smul]
  subst hLeq
  -- real scalars
  obtain ⟨hnu1, hnu2⟩ := p12_nu δ hδ (by linarith)
  set s := Real.sqrt (1-δ) with hs_def
  set r := Real.sqrt δ with hr_def
  set ν := nu δ with hν_def
  set q := Real.sqrt ν with hq_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hrr : r^2 = δ := Real.sq_sqrt hδ
  have hν0 : 0 ≤ ν := by rw [hnu1]; positivity
  have hqq : q^2 = ν := Real.sq_sqrt hν0
  have hqs : q * (1 + s) = r := by rw [hnu2]; field_simp
  have hνs : ν * (1 + s) = 1 - s := by
    rw [hnu1]; field_simp; nlinarith
  have hrq : r * q = 1 - s := by
    have : r * q * (1 + s) = (1 - s) * (1 + s) := by rw [← hqs]; nlinarith
    exact mul_right_cancel₀ (by positivity) this
  have cνs : ((1 + s : ℝ) : ℂ) * ν = 1 - s := by push_cast; exact_mod_cast (by linarith [hνs] : (1+s)*ν = 1 - s)
  have cqs : (q : ℂ) * (1 + s) = r := by exact_mod_cast hqs
  have crq : (r : ℂ) * q = 1 - s := by exact_mod_cast hrq
  have cqq : (q : ℂ) * q = ν := by exact_mod_cast (by nlinarith [hqq] : q * q = ν)
  have c1s : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 + s) ≠ 0)
  -- matrices
  set G := ℓᴴ * ℓ with hG
  have hgram : gram ((α : ℂ) • ℓ) α = G := by
    unfold gram
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    have : star (α : ℂ) = α := Complex.conj_ofReal α
    rw [this, show ((α : ℂ) ^ 2)⁻¹ * α * α = 1 by field_simp, one_smul]
  have hdil : (α : ℂ)⁻¹ • dilation ((α : ℂ) • ℓ) = dilation ℓ := by
    unfold dilation
    rw [Matrix.fromBlocks_smul, Matrix.conjTranspose_smul, smul_smul, smul_smul]
    have : star (α : ℂ) = α := Complex.conj_ofReal α
    rw [this, inv_mul_cancel₀ hα0, one_smul, one_smul]; simp
  obtain ⟨hW1, hW2⟩ := p12_unit ℓ
  rw [← hG] at hW1 hW2
  set W := (1 + G)⁻¹ with hW
  have hνG : (ν : ℂ) • G = ((q : ℂ) • ℓ)ᴴ * ((q : ℂ) • ℓ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show star (q : ℂ) = q from Complex.conj_ofReal q, cqq]
  obtain ⟨hN1, hN2⟩ := p12_unit ((q : ℂ) • ℓ)
  rw [← hνG] at hN1 hN2
  set N := (1 + (ν : ℂ) • G)⁻¹ with hN
  have hNsum : N + (ν : ℂ) • (ℓᴴ * (ℓ * N)) = 1 := by
    rw [← hN1, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hG, Matrix.mul_assoc]
  have hy : (r : ℂ) • (1 + (s : ℂ) • realCayley G)⁻¹ = (q : ℂ) • ((1 + G) * N) := by
    have h1 : (1 + (s : ℂ) • realCayley G) * (1 + G) = ((1 + s : ℝ) : ℂ) • (1 + (ν : ℂ) • G) := by
      unfold realCayley
      rw [← hW, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hW2,
        Matrix.mul_one, smul_add, smul_smul, cνs]
      push_cast; module
    have h2 : (1 + (s : ℂ) • realCayley G) * ((((1 + s : ℝ) : ℂ))⁻¹ • ((1 + G) * N)) = 1 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, hN1, smul_smul,
        inv_mul_cancel₀ (by push_cast; exact c1s), one_smul]
    rw [Matrix.inv_eq_right_inv h2, smul_smul, ← cqs]
    push_cast
    rw [mul_assoc, mul_inv_cancel₀ c1s, mul_one]
  have hcat : catalyst ((α : ℂ) • ℓ) α δ O Bin Bout = (1 + Complex.I • oracleLift O) *
      (V0 Bin * ((q : ℂ) • N) + V1 Bout * ((-Complex.I * q) • (ℓ * N))) := by
    unfold catalyst
    dsimp only
    rw [hgram, hdil, hy, p12_inj0, p12_M, Matrix.fromRows_mul, ← hG, ← hW,
      Matrix.mul_assoc, Matrix.fromCols_mul_fromRows]
    congr 3
    · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW2,
        Matrix.one_mul, smul_smul, neg_mul, mul_comm, neg_mul]
  set O' := oracleLift O with hO'
  set V₀ := V0 Bin with hV₀
  set V₁ := V1 Bout with hV₁
  have hV0 : V₀ = Matrix.fromRows Bin (0 : Matrix e a ℂ) := by
    show (inj0 : Matrix (Sum e e) e ℂ) * Bin = _
    rw [p12_inj0, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hV1 : V₁ = Matrix.fromRows (0 : Matrix e b ℂ) Bout := by
    show (inj1 : Matrix (Sum e e) e ℂ) * Bout = _
    rw [p12_inj1, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hOl : O' = Matrix.fromBlocks 0 Oᴴ O 0 := rfl
  have hOO : O' * O' = 1 := by
    rw [hOl, Matrix.fromBlocks_multiply]; simp [hO1, hO2]
  have p00 : V₀ᴴ * V₀ = 1 := by
    rw [hV0, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp [hBin]
  have p01 : V₀ᴴ * V₁ = 0 := by
    rw [hV0, hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp
  have p10 : V₁ᴴ * V₀ = 0 := by
    rw [hV0, hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp
  have p11 : V₁ᴴ * V₁ = 1 := by
    rw [hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp [hBout]
  have q00 : V₀ᴴ * (O' * V₀) = 0 := by
    rw [hV0, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]; simp
  have q01 : V₀ᴴ * (O' * V₁) = ℓᴴ := by
    rw [hV0, hV1, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp [hℓ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have q10 : V₁ᴴ * (O' * V₀) = ℓ := by
    rw [hV0, hV1, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp [hℓ, Matrix.mul_assoc]
  have q11 : V₁ᴴ * (O' * V₁) = 0 := by
    rw [hV1, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]; simp
  have k00 : ∀ X : Matrix a a ℂ, V₀ᴴ * (V₀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, p00, Matrix.one_mul]
  have k01 : ∀ X : Matrix b a ℂ, V₀ᴴ * (V₁ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, p01, Matrix.zero_mul]
  have k10 : ∀ X : Matrix a a ℂ, V₁ᴴ * (V₀ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, p10, Matrix.zero_mul]
  have k11 : ∀ X : Matrix b a ℂ, V₁ᴴ * (V₁ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, p11, Matrix.one_mul]
  have l00 : ∀ X : Matrix a a ℂ, V₀ᴴ * (O' * (V₀ * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₀ᴴ, q00, Matrix.zero_mul]
  have l01 : ∀ X : Matrix b a ℂ, V₀ᴴ * (O' * (V₁ * X)) = ℓᴴ * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₀ᴴ, q01]
  have l10 : ∀ X : Matrix a a ℂ, V₁ᴴ * (O' * (V₀ * X)) = ℓ * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₁ᴴ, q10]
  have l11 : ∀ X : Matrix b a ℂ, V₁ᴴ * (O' * (V₁ * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₁ᴴ, q11, Matrix.zero_mul]
  have kOO : ∀ X : Matrix (Sum e e) a ℂ, O' * (O' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
  rw [hcat]
  unfold LindbladQueryOptimal.Simulation.rotation K0 K1
  dsimp only
  rw [hgram, ← hV₀, ← hV₁, Matrix.fromBlocks_mul_fromRows, ← hs_def, ← hr_def, ← hν_def,
    ← hq_def, ← hN]
  congr 1
  · rw [Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul, p12_fromRows_add]
    congr 1
    · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.zero_mul, add_zero, smul_add,
        k00, k01, k10, k11, l00, l01, l10, l11, kOO, Matrix.sub_mul, hG, smul_zero, zero_add]
      rw [← hNsum]
      push_cast at cνs
      match_scalars
      · linear_combination crq - q*r*Complex.I_sq
      · linear_combination q*r*Complex.I_sq + cνs - crq
    · simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.zero_mul, add_zero, smul_add,
        k00, k01, k10, k11, l00, l01, l10, l11, kOO, Matrix.sub_mul, hG, smul_zero, zero_add]
      match_scalars
      rw [show -2 * Complex.I * (q : ℂ) / α * (α * 1) = -2 * Complex.I * q by field_simp]
      linear_combination (Complex.I*q) * Complex.I_sq
  · rw [Matrix.fromCols_mul_fromRows]
    rw [Matrix.mul_one, Matrix.mul_zero, add_zero,
      show (r : ℂ) • V₀ = (r : ℂ) • (V₀ * (N + (ν : ℂ) • (ℓᴴ * (ℓ * N)))) by
        rw [hNsum, Matrix.mul_one]]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.zero_mul, add_zero, smul_add,
        k00, k01, k10, k11, l00, l01, l10, l11, kOO, Matrix.sub_mul, Matrix.mul_sub, smul_sub,
        smul_zero, zero_add, sub_zero, Matrix.mul_zero]
    push_cast at cνs
    match_scalars
    · linear_combination q*s*Complex.I_sq - cqs
    · linear_combination -(ν:ℂ)*cqs + q*cνs + (q - q*s)*Complex.I_sq
    · ring
    · ring
    · ring

theorem solution (n a : ℕ) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
      (ha : n ≤ a) (hA : exactAccess L α O (padding n a) (padding n a)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    nu δ = δ / (1 + Real.sqrt (1-δ))^2 ∧
    LindbladQueryOptimal.Simulation.rotation (padding n a) (padding n a) δ *
      Matrix.fromRows (Matrix.fromRows (1 : Op (Bits n)) (0 : Op (Bits n)))
        (oracleLift O * catalyst L α δ O (padding n a) (padding n a)) =
      Matrix.fromRows (Matrix.fromRows (K0 L α δ) (K1 L α δ))
        (catalyst L α δ O (padding n a) (padding n a)) :=
  ⟨(p12_nu δ hδ (by linarith)).1, p12_main L α O _ _ hA δ hδ hδ'⟩
