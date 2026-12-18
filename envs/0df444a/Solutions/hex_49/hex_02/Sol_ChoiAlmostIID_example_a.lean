-- Prove2me | solution 1 for ChoiAlmostIID.example_a
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:54.470522+00:00
-- url     : https://prove2.me/submissions/e09dbf28-07d4-4f81-8dd5-6e994059a633

import Mathlib
import Definitions.hex_49.hex_c3.Def_ChoiAlmostIID_AlmostIID

open Matrix Filter Topology
open scoped ComplexOrder ENNReal

open ChoiAlmostIID

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ExA

variable {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

private lemma piTensor_mul' {n : ℕ} (M : Fin n → Matrix c b ℂ) (M' : Fin n → Matrix b a ℂ) :
    piTensor M * piTensor M' = piTensor (fun i => M i * M' i) := by
  ext y x
  simp only [Matrix.mul_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma piTensor_conjTranspose' {n : ℕ} (M : Fin n → Matrix c a ℂ) :
    (piTensor M)ᴴ = piTensor (fun i => (M i)ᴴ) := by
  ext y x
  simp only [Matrix.conjTranspose_apply, piTensor, Matrix.of_apply]
  rw [star_prod]

private lemma piTensor_sum' {n : ℕ} {ι : Type} [Fintype ι] (G : Fin n → ι → Matrix c a ℂ) :
    ∑ L : Fin n → ι, piTensor (fun i => G i (L i)) = piTensor (fun i => ∑ l, G i l) := by
  ext y x
  simp only [Matrix.sum_apply, piTensor, Matrix.of_apply]
  rw [Fintype.prod_sum]

private lemma piTensor_one' {n : ℕ} :
    piTensor (fun _ : Fin n => (1 : Matrix a a ℂ)) = 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma piTensor_single' {n : ℕ} (u v : Fin n → a) :
    piTensor (fun i => (Matrix.single (u i) (v i) (1 : ℂ) : Matrix a a ℂ)) =
      Matrix.single u v 1 := by
  ext y x
  simp only [piTensor, Matrix.of_apply, Matrix.single_apply]
  by_cases h : u = y ∧ v = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    have : ∃ i, ¬ (u i = y i ∧ v i = x i) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma tensorPowMap_single' (f : SupOp a b) (n : ℕ) (u v : Fin n → a) :
    tensorPowMap f n (Matrix.single u v 1) =
      piTensor (fun i => f (Matrix.single (u i) (v i) 1)) := by
  unfold tensorPowMap
  rw [Finset.sum_eq_single u (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single v (fun x _ hx => by simp [Matrix.single_apply, Ne.symm hx]) (by simp)]
  simp

private lemma mul_single_mul_apply' (K : Matrix b a ℂ) (u v : a) (y y' : b) :
    (K * Matrix.single u v (1 : ℂ) * Kᴴ) y y' = K y u * star (K y' v) := by
  simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, ite_and,
    Finset.sum_ite_eq, ite_mul]

private lemma permMat_one' {n : ℕ} : permMat (c := c) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp only [permMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    rw [h']
    rfl

/-- The tensor power of a Kraus channel is a Kraus channel. -/
private lemma tensorPowMap_isCPTP (Φ : SupOp a b) (N : WildeQIT.QChannel a b)
    (hN : ∀ X, Φ X = N.apply X) (n : ℕ) : IsCPTP (tensorPowMap Φ n) := by
  classical
  refine ⟨{ ι := Fin n → N.ι, K := fun L => piTensor (fun i => N.K (L i)), complete := ?_ }, ?_⟩
  · simp only [piTensor_conjTranspose', piTensor_mul']
    rw [piTensor_sum' (fun _ l => (N.K l)ᴴ * N.K l), N.complete, piTensor_one']
  · intro X
    show tensorPowMap Φ n X = ∑ L : Fin n → N.ι,
      piTensor (fun i => N.K (L i)) * X * (piTensor (fun i => N.K (L i)))ᴴ
    have key : ∀ x x' : Fin n → a, piTensor (fun i => Φ (Matrix.single (x i) (x' i) 1)) =
        ∑ L : Fin n → N.ι, piTensor (fun i => N.K (L i)) * Matrix.single x x' (1 : ℂ) *
          (piTensor (fun i => N.K (L i)))ᴴ := by
      intro x x'
      simp only [hN, WildeQIT.QChannel.apply]
      rw [← piTensor_sum' (fun i l => N.K l * Matrix.single (x i) (x' i) 1 * (N.K l)ᴴ)]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [piTensor_conjTranspose', ← piTensor_single', piTensor_mul', piTensor_mul']
    have hX : ∀ P : Matrix (Fin n → b) (Fin n → a) ℂ,
        P * X * Pᴴ = ∑ x, ∑ x', X x x' • (P * Matrix.single x x' (1 : ℂ) * Pᴴ) := by
      intro P
      have hXe : X = ∑ x, ∑ x', X x x' • Matrix.single x x' (1 : ℂ) := by
        ext i j
        simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      rw [show P * X * Pᴴ = P * (∑ x, ∑ x', X x x' • Matrix.single x x' (1 : ℂ)) * Pᴴ from
        congrArg (fun Y => P * Y * Pᴴ) hXe]
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    unfold tensorPowMap
    simp only [key, Finset.smul_sum]
    simp only [hX]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact Finset.sum_comm

end ExA

open ExA in
/-- Example (a) (Section 3.2), p. 13 (tensor-power channels): `Φ^{⊗n}` is `(n 0)`-Choi-almost-iid
along `Φ`, for every `n ≥ 1`. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b]
    [Nonempty b] (Φ : SupOp a b) (hΦ : IsCPTP Φ)
    (n : ℕ) (hn : 1 ≤ n) :
    IsChoiAlmostIID n 0 Φ (tensorPowMap Φ n) := by
  classical
  obtain ⟨N, hN⟩ := hΦ
  refine ⟨tensorPowMap_isCPTP Φ N hN n, ?_⟩
  set d : ℂ := ((Real.sqrt (Fintype.card a) : ℝ) : ℂ) with hd
  have hcard : (Fintype.card a : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdd : d⁻¹ * star d⁻¹ = (Fintype.card a : ℂ)⁻¹ := by
    rw [hd, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  let θ : (b × a) × N.ι → ℂ := fun p => d⁻¹ * N.K p.2 p.1.1 p.1.2
  let Θ : (Fin n → (b × a) × N.ι) → ℂ := piTensorVec (fun _ => θ)
  -- the partial trace of `|θ⟩⟨θ|` is the Choi state
  have hθθ : ∀ p p' : b × a, ∑ l, θ (p, l) * star (θ (p', l)) = choi Φ p p' := by
    intro p p'
    simp only [θ, choi, Matrix.of_apply, hN, WildeQIT.QChannel.apply, Matrix.sum_apply,
      mul_single_mul_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_mul, ← hdd]
    ring
  -- trace preservation of the Choi state
  have htr : ∑ p : b × a, choi Φ p p = 1 := by
    simp only [choi, Matrix.of_apply, hN, WildeQIT.QChannel.apply, Matrix.sum_apply,
      mul_single_mul_apply', ← Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    simp only []
    have : ∀ x : a, ∑ y : b, ∑ l : N.ι, N.K l y x * star (N.K l y x) = 1 := by
      intro x
      have h1 := congrFun (congrFun N.complete x) x
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq] at h1
      rw [← h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [Finset.sum_comm]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hcard
  have hθunit : ∑ p, θ p * star (θ p) = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hθθ]
    exact htr
  have hΘperm : ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → (b × a) × N.ι), Θ (x ∘ π) = Θ x := by
    intro π x
    simp only [Θ, piTensorVec, Function.comp_apply]
    exact Equiv.prod_comp π (fun i => θ (x i))
  refine ⟨N.ι, inferInstance, inferInstance, θ, ketBra Θ Θ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unit vector
    show ∑ p, star (θ p) * θ p = 1
    rw [← hθunit]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  · -- purification of the Choi state
    ext p p'
    simp only [WildeQIT.partialTraceRight, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply,
      Pi.star_apply]
    exact hθθ p p'
  · -- density operator
    refine ⟨Matrix.posSemidef_vecMulVec_self_star Θ, ?_⟩
    simp only [ketBra, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, Θ,
      piTensorVec]
    simp only [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (_ : Fin n) p => θ p * star (θ p))]
    have hθunit' : ∑ p, θ p * (starRingEnd ℂ) (θ p) = 1 := hθunit
    simp [hθunit']
  · -- the partial trace over the environments is the Choi state of the tensor power
    ext x y
    simp only [trEn, ketBra, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, Θ,
      piTensorVec, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i l => θ (x i, l) * star (θ (y i, l)))]
    simp only [hθθ]
    simp only [choiSites, Matrix.of_apply, tensorPowMap_single', piTensor, Fintype.card_fun,
      Fintype.card_fin]
    simp only [choi, Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow, inv_pow]
  · -- permutation invariance
    intro π
    ext x x'
    simp only [permConj, permMat, ketBra, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    simp [ite_mul, Finset.sum_ite_eq', hΘperm]
  · -- support in the span of the defect set
    have hmem : Θ ∈ defectSet n (n - 0) θ := by
      refine ⟨0, by omega, 1, fun _ => 1, ?_⟩
      rw [permMat_one', Matrix.one_mulVec]
      ext x
      simp only [mul_one, Θ, piTensorVec]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
    rintro v ⟨w, rfl⟩
    rw [Matrix.toLin'_apply, ketBra, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
