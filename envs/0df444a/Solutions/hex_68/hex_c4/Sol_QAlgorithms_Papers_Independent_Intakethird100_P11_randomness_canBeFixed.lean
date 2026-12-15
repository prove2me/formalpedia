-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P11.randomness_canBeFixed
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:47:57.234699+00:00
-- url     : https://prove2.me/submissions/3b8b9972-660e-44fb-a947-e8bd2bb6ab92

import Definitions.hex_22.hex_f9.Def_QAlgorithms_Papers_Independent_Intakethird100_P11

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ComplexConjugate Matrix Kronecker

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P11

open QAlgorithms.Papers.Independent.Dependency50.P19 (both first)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

attribute [local instance] Classical.propDecidable Classical.decEq

/-- Kraus form over an arbitrary finite index type. -/
def KOK {ι κ : Type*} [Fintype ι] [Fintype κ] (Φ : Superop ι κ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (E : K → Matrix κ ι ℂ), ∑ j, (E j)ᴴ * E j = 1 ∧
    ∀ ρ, Φ ρ = ∑ j, E j * ρ * (E j)ᴴ

lemma KOK_of_channel {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {Φ : Superop ι κ}
    (h : IsChannel Φ) : KOK Φ := by
  obtain ⟨m, E, h1, h2⟩ := h
  exact ⟨Fin m, inferInstance, E, by have h1' := h1; unfold IsKrausFamily at h1'; convert h1', fun ρ => h2 ρ⟩

lemma KOK_comp {ι κ θ : Type*} [Fintype ι] [Fintype κ] [Fintype θ] {Φ : Superop ι κ}
    {Ψ : Superop κ θ} (h : KOK Φ) (h' : KOK Ψ) : KOK (Ψ ∘ Φ) := by
  obtain ⟨K, _, E, h1, h2⟩ := h
  obtain ⟨L, _, D, g1, g2⟩ := h'
  refine ⟨L × K, inferInstance, fun p => D p.1 * E p.2, ?_, ?_⟩
  · rw [Fintype.sum_prod_type_right]
    simp_rw [Matrix.conjTranspose_mul]
    have : ∀ j : K, ∑ l : L, ((E j)ᴴ * (D l)ᴴ) * (D l * E j) = (E j)ᴴ * E j := by
      intro j
      have : ∑ l : L, ((E j)ᴴ * (D l)ᴴ) * (D l * E j) = (E j)ᴴ * (∑ l, (D l)ᴴ * D l) * E j := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rw [this, g1, Matrix.mul_one]
    simp_rw [this]
    exact h1
  · intro ρ
    simp only [Function.comp, h2, g2, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type_right,
      Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.mul_assoc]

lemma sum_kron_one {K X Z : Type*} [Fintype K] [Fintype X] [Fintype Z] (A : K → Matrix X X ℂ) :
    ∑ j, (A j ⊗ₖ (1 : Matrix Z Z ℂ)) = (∑ j, A j) ⊗ₖ (1 : Matrix Z Z ℂ) := by
  ext ⟨a, z⟩ ⟨b, z'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

lemma sum_one_kron {K X Z : Type*} [Fintype K] [Fintype X] [Fintype Z] (A : K → Matrix X X ℂ) :
    ∑ j, ((1 : Matrix Z Z ℂ) ⊗ₖ A j) = (1 : Matrix Z Z ℂ) ⊗ₖ (∑ j, A j) := by
  ext ⟨z, a⟩ ⟨z', b⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

lemma KOK_first {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {F : Superop X Y}
    (h : KOK F) : KOK (first (Z := Z) F) := by
  obtain ⟨K, _, E, h1, h2⟩ := h
  refine ⟨K, inferInstance, fun j => E j ⊗ₖ (1 : Matrix Z Z ℂ), ?_, ?_⟩
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, sum_kron_one]
    rw [h1, Matrix.one_kronecker_one]
    convert rfl <;> rfl
  · intro ρ
    ext ⟨y, z⟩ ⟨y', z'⟩
    simp [first, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.conjTranspose_apply]
    have h3 := h2 (Matrix.of fun a b => (ρ : (X × Z) → (X × Z) → ℂ) (a, z) (b, z'))
    rw [show (fun a b => (ρ : (X × Z) → (X × Z) → ℂ) (a, z) (b, z')) = Matrix.of fun a b => (ρ : (X × Z) → (X × Z) → ℂ) (a, z) (b, z') from rfl, h3]
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma KOK_idTensor {R ι κ : Type*} [Fintype R] [Fintype ι] [Fintype κ] {G : Superop ι κ}
    (h : KOK G) : KOK (idTensorSuperop (R := R) G) := by
  obtain ⟨K, _, E, h1, h2⟩ := h
  refine ⟨K, inferInstance, fun j => (1 : Matrix R R ℂ) ⊗ₖ E j, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, sum_one_kron]
    rw [h1, Matrix.one_kronecker_one]
    convert rfl <;> rfl
  · intro ρ
    ext ⟨r, y⟩ ⟨r', y'⟩
    simp [idTensorSuperop, h2, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Matrix.conjTranspose_apply]
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, apply_ite, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']


lemma trpure {X : Type*} [Fintype X] (ψ : EuclideanSpace ℂ X) (E : Matrix X X ℂ) :
    (pureDensity ψ * (E * pureDensity ψ * Eᴴ)).trace
      = (∑ b, ∑ c, conj (ψ b) * E b c * ψ c) * conj (∑ b, ∑ c, conj (ψ b) * E b c * ψ c) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply,
    Matrix.conjTranspose_apply, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [Complex.star_def]
  ring

lemma re_star_dot {X : Type*} [Fintype X] (w : X → ℂ) :
    (star w ⬝ᵥ w).re = ∑ b, ‖w b‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma norm_mulVec_sq {X : Type*} [Fintype X] (E : Matrix X X ℂ) (ψ : X → ℂ) :
    ∑ b, ‖(E *ᵥ ψ) b‖ ^ 2 = (star ψ ⬝ᵥ (Eᴴ * E) *ᵥ ψ).re := by
  rw [← re_star_dot, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

lemma sum_norm_mulVec_sq {K X : Type*} [Fintype K] [Fintype X] (E : K → Matrix X X ℂ)
    (h1 : ∑ j, (E j)ᴴ * E j = 1) (ψ : X → ℂ) :
    ∑ j, ∑ b, ‖(E j *ᵥ ψ) b‖ ^ 2 = ∑ b, ‖ψ b‖ ^ 2 := by
  simp only [norm_mulVec_sq]
  rw [← Complex.re_sum]
  have : ∑ i, star ψ ⬝ᵥ ((E i)ᴴ * E i) *ᵥ ψ = star ψ ⬝ᵥ (∑ i, (E i)ᴴ * E i) *ᵥ ψ := by
    simp [Matrix.sum_mulVec, dotProduct_sum]
  rw [this, h1, Matrix.one_mulVec, re_star_dot]

lemma cs_bound {X : Type*} [Fintype X] (ψ : EuclideanSpace ℂ X) (E : Matrix X X ℂ) :
    ‖∑ b, ∑ c, conj (ψ b) * E b c * ψ c‖ ^ 2 ≤
      (∑ b, ‖ψ b‖ ^ 2) * ∑ b, ‖(E *ᵥ ψ.ofLp) b‖ ^ 2 := by
  set w : EuclideanSpace ℂ X := WithLp.toLp 2 (E *ᵥ ψ.ofLp) with hw
  have h := norm_inner_le_norm (𝕜 := ℂ) ψ w
  have e1 : ∑ b, ∑ c, conj (ψ b) * E b c * ψ c = inner ℂ ψ w := by
    simp only [PiLp.inner_apply, hw, Matrix.mulVec, dotProduct, WithLp.ofLp_toLp, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [e1]
  have h2 : ‖inner ℂ ψ w‖ ^ 2 ≤ (‖ψ‖ * ‖w‖) ^ 2 := by gcongr
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]


lemma fid_bound {X : Type*} [Fintype X] (ψ : EuclideanSpace ℂ X)
    {Φ : Superop X X} (h : KOK Φ) :
    0 ≤ effectProb (pureDensity ψ) (Φ (pureDensity ψ)) ∧
      effectProb (pureDensity ψ) (Φ (pureDensity ψ)) ≤ (∑ b, ‖ψ b‖ ^ 2) ^ 2 := by
  obtain ⟨K, _, E, h1, h2⟩ := h
  have e : effectProb (pureDensity ψ) (Φ (pureDensity ψ)) =
      ∑ j, ‖∑ b, ∑ c, conj (ψ b) * E j b c * ψ c‖ ^ 2 := by
    rw [effectProb, h2, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trpure, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [e]
  refine ⟨Finset.sum_nonneg fun j _ => by positivity, ?_⟩
  calc ∑ j, ‖∑ b, ∑ c, conj (ψ b) * E j b c * ψ c‖ ^ 2
      ≤ ∑ j, (∑ b, ‖ψ b‖ ^ 2) * ∑ b, ‖(E j *ᵥ ψ.ofLp) b‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => cs_bound ψ (E j)
    _ = (∑ b, ‖ψ b‖ ^ 2) ^ 2 := by
        rw [← Finset.mul_sum, sum_norm_mulVec_sq E h1 ψ.ofLp, sq]


lemma output_KOK {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {n da db : ℕ} (c : DistributedBlockCode A B n da db) : KOK c.output := by
  have hA := KOK_of_channel c.alice_channel
  have hB := KOK_of_channel c.bob_channel
  have hD := KOK_of_channel c.decoder_channel
  exact KOK_comp (KOK_comp (KOK_first hA) (KOK_idTensor hB)) hD

theorem solution {I A B Omega : Type*}
    [Fintype I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [MeasurableSpace Omega] (mu : Measure Omega) [IsProbabilityMeasure mu]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (htotal : ∑ i, p i = 1)
    (v : I → EuclideanSpace ℂ (A × B)) (hv : ∀ i, IsState (v i))
    (n da db : ℕ) (codes : Omega → DistributedBlockCode A B n da db)
    (hmeas : Measurable (fun seed => finiteFidelity p v (codes seed))) :
    Integrable (fun seed => finiteFidelity p v (codes seed)) mu ∧
      ∃ seed, (∫ s, finiteFidelity p v (codes s) ∂mu) ≤ finiteFidelity p v (codes seed) := by
  have hb : ∀ seed, 0 ≤ finiteFidelity p v (codes seed) ∧ finiteFidelity p v (codes seed) ≤
      ∑ w : Fin n → I, (∏ t, p (w t)) * (∑ x, ‖sourceWordVector v w x‖ ^ 2) ^ 2 := by
    intro seed
    have hw : ∀ w : Fin n → I, 0 ≤ ∏ t, p (w t) := fun w => Finset.prod_nonneg fun t _ => hp _
    refine ⟨Finset.sum_nonneg fun w _ => mul_nonneg (hw w) ?_, Finset.sum_le_sum fun w _ => ?_⟩
    · exact (fid_bound _ (output_KOK (codes seed))).1
    · exact mul_le_mul_of_nonneg_left (fid_bound _ (output_KOK (codes seed))).2 (hw w)
  have hint : Integrable (fun seed => finiteFidelity p v (codes seed)) mu := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (∑ w : Fin n → I, (∏ t, p (w t)) * (∑ x, ‖sourceWordVector v w x‖ ^ 2) ^ 2)
      (Filter.Eventually.of_forall fun seed => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb seed).1]
    exact (hb seed).2
  exact ⟨hint, exists_integral_le hint⟩

end
