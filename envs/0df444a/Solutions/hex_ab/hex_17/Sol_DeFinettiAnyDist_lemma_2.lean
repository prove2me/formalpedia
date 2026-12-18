-- Prove2me | solution 1 for DeFinettiAnyDist.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:26:44.085668+00:00
-- url     : https://prove2.me/submissions/6d3eaf60-8ee8-4d4f-952f-a0d71763bb4a

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting

set_option autoImplicit false
set_option linter.all false

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

open DeFinettiAnyDist

namespace L1Aux

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma map_eq (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ) (U : Matrix.unitaryGroup α ℂ) :
    Measure.map (fun v => (U : Matrix α α ℂ) *ᵥ v) μ = μ := by
  ext s hs
  rw [Measure.map_apply _ hs]
  · exact hμ.2.2 U s hs
  · exact (Continuous.matrix_mulVec continuous_const continuous_id).measurable

lemma integral_inv (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ) (U : Matrix.unitaryGroup α ℂ)
    (f : (α → ℂ) → ℂ) (hf : Continuous f) :
    ∫ v, f ((U : Matrix α α ℂ) *ᵥ v) ∂μ = ∫ v, f v ∂μ := by
  conv_rhs => rw [← map_eq μ hμ U]
  rw [integral_map]
  · exact (Continuous.matrix_mulVec continuous_const continuous_id).aemeasurable
  · exact hf.aestronglyMeasurable

lemma norm_le_one_of_unit (v : α → ℂ) (hv : IsUnitVec v) (a : α) : ‖v a‖ ≤ 1 := by
  unfold IsUnitVec at hv
  have h1 : ‖v a‖ ^ 2 ≤ ∑ b, ‖v b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖v b‖ ^ 2) (fun b _ => by positivity) (Finset.mem_univ a)
  rw [hv] at h1
  nlinarith [norm_nonneg (v a)]

/-- Monomials `Π_t φ(i_t) conj(φ(j_t))`. -/
def mono {ι : Type*} [Fintype ι] (i j : ι → α) (v : α → ℂ) : ℂ := ∏ t, v (i t) * star (v (j t))

lemma mono_cont {ι : Type*} [Fintype ι] (i j : ι → α) : Continuous (mono i j) := by
  unfold mono
  apply continuous_finset_prod
  intro t _
  exact (continuous_apply _).mul ((continuous_apply _).star)

lemma mono_integrable (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ) {ι : Type*} [Fintype ι] (i j : ι → α) :
    Integrable (mono i j) μ := by
  haveI := hμ.1
  apply Integrable.mono' (integrable_const (1 : ℝ)) (mono_cont i j).aestronglyMeasurable
  filter_upwards [hμ.2.1] with v hv
  unfold mono
  rw [norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro t _
  rw [norm_mul, norm_star]
  have h1 := norm_le_one_of_unit v hv (i t)
  have h2 := norm_le_one_of_unit v hv (j t)
  nlinarith [norm_nonneg (v (i t)), norm_nonneg (v (j t))]

/-- Counts. -/
def cnt {ι : Type*} [Fintype ι] (i : ι → α) (a : α) : ℕ := (Finset.univ.filter (fun t => i t = a)).card

lemma prod_ite_pow {ι : Type*} [Fintype ι] (i : ι → α) (a : α) (z : ℂ) :
    ∏ t, (if i t = a then z else 1) = z ^ cnt i a := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

lemma phase_vanish (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ) {ι : Type*} [Fintype ι] (i j : ι → α)
    (a : α) (ha : cnt i a ≠ cnt j a) : ∫ v, mono i j v ∂μ = 0 := by
  set p : ℤ := (cnt i a : ℤ) - (cnt j a : ℤ) with hp
  have hp0 : (p : ℝ) ≠ 0 := by
    rw [hp]; push_cast; intro h; apply ha; exact_mod_cast (sub_eq_zero.mp h)
  set θ : ℝ := Real.pi / p with hθ
  set z : ℂ := Complex.exp (θ * Complex.I) with hz
  set u : α → ℂ := fun b => if b = a then z else 1 with hu
  have hunorm : ∀ b, star (u b) * u b = 1 := by
    intro b
    simp only [hu]
    split_ifs
    · rw [hz, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      simp [Complex.conj_ofReal]
    · simp
  set U : Matrix.unitaryGroup α ℂ := ⟨diagonal u, by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext b
    rw [Pi.star_apply, mul_comm]
    exact hunorm b⟩ with hU
  have hfac : ∀ v, mono i j ((U : Matrix α α ℂ) *ᵥ v) = -mono i j v := by
    intro v
    simp only [hU, mono, mulVec_diagonal]
    have : ∀ t, u (i t) * v (i t) * star (u (j t) * v (j t)) =
        (u (i t) * star (u (j t))) * (v (i t) * star (v (j t))) := by
      intro t; rw [star_mul']; ring
    simp_rw [this]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have h1 : ∏ t, u (i t) = z ^ cnt i a := by
      rw [← prod_ite_pow]
    have h2 : ∏ t, star (u (j t)) = (star z) ^ cnt j a := by
      rw [← prod_ite_pow]
      apply Finset.prod_congr rfl
      intro t _
      simp only [hu]
      split_ifs <;> simp
    rw [h1, h2]
    have h3 : z ^ cnt i a * (star z) ^ cnt j a = -1 := by
      rw [hz, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      have : (cnt i a : ℂ) * (θ * Complex.I) + (cnt j a : ℂ) * (starRingEnd ℂ) (θ * Complex.I) =
          Real.pi * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
        have hpθ : (p : ℂ) * (θ : ℂ) = Real.pi := by
          rw [hθ]; push_cast
          have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
          field_simp
        have hpc : ((cnt i a : ℂ) - (cnt j a : ℂ)) = (p : ℂ) := by rw [hp]; push_cast; ring
        calc (cnt i a : ℂ) * (θ * Complex.I) + (cnt j a : ℂ) * (θ * -Complex.I)
            = ((cnt i a : ℂ) - (cnt j a : ℂ)) * θ * Complex.I := by ring
          _ = Real.pi * Complex.I := by rw [hpc, hpθ]
      rw [this, Complex.exp_pi_mul_I]
    rw [h3]
    ring
  have key := integral_inv μ hμ U (mono i j) (mono_cont i j)
  simp_rw [hfac, integral_neg] at key
  have : (2 : ℂ) * ∫ v, mono i j v ∂μ = 0 := by rw [two_mul]; nth_rw 1 [← key]; ring
  simpa using this

lemma exists_unitary_row (ψ : α → ℝ) (hψ : ∑ a, ψ a ^ 2 = 1) (a₀ : α) :
    ∃ U : Matrix.unitaryGroup α ℂ, ∀ v : α → ℂ, ((U : Matrix α α ℂ) *ᵥ v) a₀ = ∑ a, (ψ a : ℂ) * v a := by
  by_cases h : ψ a₀ = 1
  · refine ⟨1, fun v => ?_⟩
    have hz : ∀ b, b ≠ a₀ → ψ b = 0 := by
      intro b hb
      have h1 : ψ a₀ ^ 2 + ψ b ^ 2 ≤ ∑ a, ψ a ^ 2 := by
        have hp := Finset.sum_pair (f := fun a => ψ a ^ 2) hb.symm
        rw [← hp]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      rw [hψ, h] at h1
      nlinarith [sq_nonneg (ψ b)]
    rw [Finset.sum_eq_single a₀ (fun b _ hb => by rw [hz b hb]; simp) (by simp), h]
    simp
  · have hle : ψ a₀ ^ 2 ≤ 1 := by
      rw [← hψ]
      exact Finset.single_le_sum (f := fun a => ψ a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
    have hlt : ψ a₀ < 1 := by
      rcases lt_or_eq_of_le (show ψ a₀ ≤ 1 by nlinarith [sq_nonneg (ψ a₀ - 1)]) with h' | h'
      · exact h'
      · exact absurd h' h
    set wr : α → ℝ := fun b => (if b = a₀ then 1 else 0) - ψ b with hwr
    set w : α → ℂ := fun b => ((wr b : ℝ) : ℂ) with hw
    set sr : ℝ := 2 * (1 - ψ a₀) with hsr
    have hsr0 : sr ≠ 0 := by rw [hsr]; intro h0; linarith
    have hss : ∑ b, wr b ^ 2 = sr := by
      simp only [hwr, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hψ]
      simp only [ite_pow, one_pow, zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul]
      rw [hsr]; ring
    have hwdot : w ⬝ᵥ w = (sr : ℂ) := by
      simp only [dotProduct, hw]
      rw [← hss]; push_cast; simp only [sq]
    set c : ℂ := ((2 / sr : ℝ) : ℂ) with hc
    set H : Matrix α α ℂ := 1 - c • vecMulVec w w with hH
    have hstar_w : star w = w := by
      funext b; simp [hw, Complex.conj_ofReal]
    have hHh : star H = H := by
      rw [hH, star_sub, star_one, star_smul, star_eq_conjTranspose (vecMulVec w w), conjTranspose_vecMulVec,
        hstar_w]
      congr 2
      rw [hc]; simp [Complex.conj_ofReal]
    have hHH : H * H = 1 := by
      rw [hH, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, Matrix.smul_mul, Matrix.mul_smul,
        vecMulVec_mul_vecMulVec, hwdot, vecMulVec_smul, smul_smul, smul_smul]
      have : c * c * (sr : ℂ) = 2 * c := by
        rw [hc]; push_cast; field_simp
      rw [this]
      have h2 : (2 * c) • vecMulVec w w = c • vecMulVec w w + c • vecMulVec w w := by
        rw [two_mul, add_smul]
      rw [h2]; abel
    refine ⟨⟨H, by rw [Matrix.mem_unitaryGroup_iff, hHh, hHH]⟩, fun v => ?_⟩
    show (H *ᵥ v) a₀ = _
    rw [hH, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hwa : w a₀ = ((1 - ψ a₀ : ℝ) : ℂ) := by simp [hw, hwr]
    have hcw : c * w a₀ = 1 := by
      rw [hc, hwa, hsr]; push_cast
      have : (1 : ℂ) - (ψ a₀ : ℂ) ≠ 0 := by
        intro h0; apply h; exact_mod_cast (sub_eq_zero.mp h0).symm
      field_simp
    have hwv : w ⬝ᵥ v = v a₀ - ∑ a, (ψ a : ℂ) * v a := by
      have hb : ∀ b, w b * v b = (if b = a₀ then v b else 0) - (ψ b : ℂ) * v b := by
        intro b; simp only [hw, hwr]; push_cast; split_ifs <;> push_cast <;> ring
      simp only [dotProduct]
      rw [Finset.sum_congr rfl (fun b _ => hb b), Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp
    simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
    rw [← mul_assoc, hcw, one_mul, hwv]
    ring

section Psym

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entries of the symmetrizer on `ι`-indexed tensors. -/
noncomputable def Psym (i j : ι → α) : ℂ :=
  ((Fintype.card ι).factorial : ℂ)⁻¹ * ((Finset.univ.filter (fun σ : Equiv.Perm ι => i = j ∘ σ.symm)).card : ℂ)

lemma Psym_perm_right (i j : ι → α) (τ : Equiv.Perm ι) : Psym i (j ∘ τ) = Psym i j := by
  unfold Psym
  congr 2
  apply Finset.card_bij (fun σ _ => σ * τ⁻¹)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [hσ]; funext t
    simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]
  · intro σ _ σ' _ h; exact mul_right_cancel h
  · intro σ' hσ'
    refine ⟨σ' * τ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
    rw [hσ']; funext t
    simp [Equiv.Perm.mul_def]

lemma Psym_perm_left (i j : ι → α) (τ : Equiv.Perm ι) : Psym (i ∘ τ) j = Psym i j := by
  unfold Psym
  congr 2
  apply Finset.card_bij (fun σ _ => τ * σ)
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    funext t
    have := congrFun hσ (τ.symm t)
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    rw [this]
    simp [Equiv.Perm.mul_def]
  · intro σ _ σ' _ h; exact mul_left_cancel h
  · intro σ' hσ'
    refine ⟨τ⁻¹ * σ', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
    funext t
    simp only [Function.comp]
    rw [hσ']
    simp [Equiv.Perm.mul_def, Equiv.Perm.inv_def]

lemma cnt_comp_perm (j : ι → α) (σ : Equiv.Perm ι) : cnt (j ∘ σ) = cnt j := by
  funext a
  unfold cnt
  apply Finset.card_bij (fun t _ => σ t)
  · intro t ht; simpa using ht
  · intro t _ t' _ h; exact σ.injective h
  · intro t ht
    refine ⟨σ.symm t, ?_, by simp⟩
    simpa using ht

lemma Psym_vanish (i j : ι → α) (h : cnt i ≠ cnt j) : Psym i j = 0 := by
  unfold Psym
  have : (Finset.univ.filter (fun σ : Equiv.Perm ι => i = j ∘ σ.symm)) = ∅ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hσ
    apply h
    rw [hσ, cnt_comp_perm]
  rw [this]; simp

lemma Psym_row (i : ι → α) : ∑ j, Psym i j = 1 := by
  unfold Psym
  rw [← Finset.mul_sum]
  have : ∑ j : ι → α, (((Finset.univ.filter (fun σ : Equiv.Perm ι => i = j ∘ σ.symm)).card : ℕ) : ℂ) =
      ((Fintype.card (Equiv.Perm ι) : ℕ) : ℂ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [← Finset.card_sigma]
    rw [← Finset.card_univ]
    apply Finset.card_bij (fun p _ => p.2)
    · intro p _; exact Finset.mem_univ _
    · intro p hp p' hp' h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp hp'
      have : p.1 = p'.1 := by
        funext t
        have h1 := congrFun hp (p.2 t)
        have h2 := congrFun hp' (p'.2 t)
        simp only [Function.comp, Equiv.symm_apply_apply] at h1 h2
        rw [← h1, ← h2, h]
      exact Sigma.ext this (heq_of_eq h)
    · intro σ _
      refine ⟨⟨i ∘ σ, σ⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      funext t; simp
  rw [this, Fintype.card_perm]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

lemma exists_perm_of_cnt (i j : ι → α) (h : cnt i = cnt j) : ∃ σ : Equiv.Perm ι, j = i ∘ σ := by
  have hcard : ∀ a, Fintype.card {t // j t = a} = Fintype.card {t // i t = a} := by
    intro a
    have := congrFun h a
    unfold cnt at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact this.symm
  let e : ∀ a, {t // j t = a} ≃ {t // i t = a} := fun a => Fintype.equivOfCardEq (hcard a)
  refine ⟨Equiv.ofFiberEquiv e, ?_⟩
  funext t
  simp only [Function.comp]
  exact (Equiv.ofFiberEquiv_map e t).symm

/-- Size of the class of `i`. -/
def Ncl (i : ι → α) : ℕ := (Finset.univ.filter (fun j : ι → α => cnt j = cnt i)).card

lemma Ncl_pos (i : ι → α) : 0 < Ncl i := Finset.card_pos.mpr ⟨i, by simp⟩

lemma Psym_class (i j : ι → α) (h : cnt i = cnt j) : Psym i j = Psym i i := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_cnt i j h
  exact Psym_perm_right i i σ

lemma Ncl_Psym (i : ι → α) : (Ncl i : ℂ) * Psym i i = 1 := by
  rw [← Psym_row i]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => cnt j = cnt i)]
  rw [Finset.sum_congr rfl (fun j hj => Psym_class i j (Finset.mem_filter.mp hj).2.symm)]
  have h2 : ∑ x ∈ Finset.univ.filter (fun j => ¬ cnt j = cnt i), Psym i x = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : ¬ cnt j = cnt i := (Finset.mem_filter.mp hj).2
    exact Psym_vanish i j (fun h => hj' h.symm)
  rw [h2, add_zero, Finset.sum_const, nsmul_eq_mul]
  rfl

end Psym

section Psym2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma Psym_eq_sum (i j : ι → α) :
    Psym i j = ((Fintype.card ι).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm ι, if i = j ∘ σ.symm then (1 : ℂ) else 0 := by
  unfold Psym
  rw [Finset.sum_boole]

lemma prod_comp_perm (y : α → ℂ) (j : ι → α) (σ : Equiv.Perm ι) :
    ∏ t, y ((j ∘ σ) t) = ∏ t, y (j t) := Equiv.prod_comp σ (fun t => y (j t))

lemma Psym_quad (y : α → ℂ) :
    ∑ i : ι → α, ∑ j : ι → α, (∏ t, y (i t)) * (∏ t, y (j t)) * Psym i j =
      (∑ a, y a ^ 2) ^ Fintype.card ι := by
  have h1 : ∀ (j : ι → α) (σ : Equiv.Perm ι), ∑ i : ι → α, (∏ t, y (i t)) * (∏ t, y (j t)) *
      (((Fintype.card ι).factorial : ℂ)⁻¹ * (if i = j ∘ σ.symm then 1 else 0)) =
      ((Fintype.card ι).factorial : ℂ)⁻¹ * (∏ t, y (j t)) ^ 2 := by
    intro j σ
    rw [Finset.sum_eq_single (j ∘ σ.symm)]
    · rw [if_pos rfl, prod_comp_perm]; ring
    · intro i _ hi; rw [if_neg hi]; ring
    · simp
  have hfact : ((Fintype.card ι).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc ∑ i : ι → α, ∑ j : ι → α, (∏ t, y (i t)) * (∏ t, y (j t)) * Psym i j
      = ∑ j : ι → α, ∑ σ : Equiv.Perm ι, ∑ i : ι → α, (∏ t, y (i t)) * (∏ t, y (j t)) *
          (((Fintype.card ι).factorial : ℂ)⁻¹ * (if i = j ∘ σ.symm then 1 else 0)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Psym_eq_sum, Finset.mul_sum, Finset.mul_sum]
    _ = ∑ j : ι → α, (∏ t, y (j t)) ^ 2 := by
        apply Finset.sum_congr rfl; intro j _
        simp_rw [h1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hfact, one_mul]
    _ = (∑ a, y a ^ 2) ^ Fintype.card ι := by
        rw [← Finset.card_univ (α := ι), ← Finset.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.prod_pow]

end Psym2

section Poly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def expo (i : ι → α) : α →₀ ℕ := ∑ t, Finsupp.single (i t) 2

lemma expo_apply (i : ι → α) (a : α) : expo i a = 2 * cnt i a := by
  unfold expo cnt
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

lemma expo_eq_iff (i i' : ι → α) : expo i = expo i' ↔ cnt i = cnt i' := by
  constructor
  · intro h; funext a
    have := DFunLike.congr_fun h a
    rw [expo_apply, expo_apply] at this
    omega
  · intro h; ext a
    rw [expo_apply, expo_apply, h]

lemma poly_lemma (r : (ι → α) → ℝ) (hr : ∀ i i', cnt i = cnt i' → r i = r i')
    (h : ∀ y : α → ℝ, ∑ i : ι → α, r i * ∏ t, y (i t) ^ 2 = 0) : ∀ i, r i = 0 := by
  intro i₀
  set p : MvPolynomial α ℝ := ∑ i : ι → α, MvPolynomial.C (r i) * MvPolynomial.monomial (expo i) 1 with hp
  have hmono : ∀ i : ι → α, MvPolynomial.monomial (expo i) (1 : ℝ) = ∏ t, MvPolynomial.X (i t) ^ 2 := by
    intro i
    unfold expo
    rw [MvPolynomial.monomial_sum_one]
    simp_rw [MvPolynomial.X_pow_eq_monomial]
  have hp0 : p = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero, hp, map_sum]
    simp_rw [hmono, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
    exact h y
  have hcoeff := congrArg (MvPolynomial.coeff (expo i₀)) hp0
  rw [hp, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at hcoeff
  simp_rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero] at hcoeff
  rw [← Finset.sum_filter] at hcoeff
  rw [Finset.sum_congr rfl (fun i hi => hr i i₀ ((expo_eq_iff i i₀).mp (Finset.mem_filter.mp hi).2))]
    at hcoeff
  rw [Finset.sum_const, nsmul_eq_mul] at hcoeff
  have hpos : (0 : ℝ) < ((Finset.univ.filter (fun i : ι → α => expo i = expo i₀)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i₀, by simp⟩
  exact (mul_eq_zero.mp hcoeff).resolve_left hpos.ne'

end Poly

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def symOf (i : ι → α) : Sym α (Fintype.card ι) :=
  ⟨Multiset.map i Finset.univ.val, by rw [Multiset.card_map]; rfl⟩

lemma symOf_coe (k : ι → α) : ((symOf k : Sym α (Fintype.card ι)) : Multiset α) =
    Multiset.map k Finset.univ.val := rfl

lemma symOf_eq_iff (i j : ι → α) : symOf i = symOf j ↔ cnt i = cnt j := by
  rw [← Sym.coe_inj, symOf_coe, symOf_coe, Multiset.ext]
  constructor
  · intro h; funext a
    have := h a
    rw [Multiset.count_map, Multiset.count_map] at this
    unfold cnt
    have e1 : ∀ k : ι → α, (Finset.univ.filter (fun t => k t = a)).card =
        Multiset.card (Multiset.filter (fun t => a = k t) Finset.univ.val) := by
      intro k
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      apply Multiset.filter_congr
      intro t _; exact eq_comm
    rw [e1, e1, this]
  · intro h a
    rw [Multiset.count_map, Multiset.count_map]
    have := congrFun h a
    unfold cnt at this
    have e1 : ∀ k : ι → α, (Finset.univ.filter (fun t => k t = a)).card =
        Multiset.card (Multiset.filter (fun t => a = k t) Finset.univ.val) := by
      intro k
      rw [Finset.card_def, Finset.filter_val]
      congr 1
      apply Multiset.filter_congr
      intro t _; exact eq_comm
    rw [← e1, ← e1, this]

lemma symOf_surj (s : Sym α (Fintype.card ι)) : ∃ i : ι → α, symOf i = s := by
  set e := Fintype.equivFin ι
  set l := s.1.toList with hl
  have hlen : l.length = Fintype.card ι := by rw [hl, Multiset.length_toList]; exact s.2
  refine ⟨fun t => l.get ⟨e t, by rw [hlen]; exact (e t).isLt⟩, ?_⟩
  apply Subtype.ext
  simp only [symOf]
  have h1 : Multiset.map (fun t => l.get ⟨e t, by rw [hlen]; exact (e t).isLt⟩) Finset.univ.val =
      Multiset.map (fun k : Fin (Fintype.card ι) => l.get ⟨k, by rw [hlen]; exact k.isLt⟩)
        (Multiset.map e Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [h1]
  have h2 : Multiset.map e (Finset.univ : Finset ι).val = (Finset.univ : Finset (Fin (Fintype.card ι))).val := by
    have := Finset.map_univ_equiv e
    rw [← this]
    rfl
  rw [h2, Fin.univ_val_map]
  have h3 : List.ofFn (fun k : Fin (Fintype.card ι) => l.get ⟨k, by rw [hlen]; exact k.isLt⟩) = l := by
    apply List.ext_get
    · simp [hlen]
    · intro n h1 h2; simp
  rw [h3, hl, Multiset.coe_toList]

lemma sum_inv_Ncl : ∑ i : ι → α, ((Ncl i : ℕ) : ℂ)⁻¹ = (Fintype.card (Sym α (Fintype.card ι)) : ℂ) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := symOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [show ((Fintype.card (Sym α (Fintype.card ι)) : ℕ) : ℂ) = ∑ s : Sym α (Fintype.card ι), (1 : ℂ) by simp]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨i₀, hi₀⟩ := symOf_surj s
  have hN : ∀ i ∈ Finset.univ.filter (fun i : ι → α => symOf i = s),
      ((Ncl i : ℕ) : ℂ)⁻¹ = (((Finset.univ.filter (fun i : ι → α => symOf i = s)).card : ℕ) : ℂ)⁻¹ := by
    intro i hi
    have hi' : symOf i = s := (Finset.mem_filter.mp hi).2
    congr 2
    unfold Ncl
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hi', symOf_eq_iff]
  rw [Finset.sum_congr rfl hN, Finset.sum_const, nsmul_eq_mul]
  have hpos : ((Finset.univ.filter (fun i : ι → α => symOf i = s)).card : ℂ) ≠ 0 := by
    have : 0 < (Finset.univ.filter (fun i : ι → α => symOf i = s)).card :=
      Finset.card_pos.mpr ⟨i₀, by simp [hi₀]⟩
    exact_mod_cast this.ne'
  rw [mul_inv_cancel₀ hpos]

end Count

section Moment

variable (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ)

noncomputable def Kmom (a₀ : α) (m : ℕ) : ℂ := ∫ v, ((Complex.normSq (v a₀) ^ m : ℝ) : ℂ) ∂μ

include hμ in
lemma dir_moment (ψ : α → ℝ) (hψ : ∑ a, ψ a ^ 2 = 1) (a₀ : α) (m : ℕ) :
    ∫ v, ((Complex.normSq (∑ a, (ψ a : ℂ) * v a) ^ m : ℝ) : ℂ) ∂μ = Kmom μ a₀ m := by
  obtain ⟨U, hU⟩ := exists_unitary_row ψ hψ a₀
  have hc : Continuous (fun v : α → ℂ => ((Complex.normSq (v a₀) ^ m : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Complex.continuous_normSq.comp (continuous_apply a₀)).pow m)
  have := integral_inv μ hμ U (fun v : α → ℂ => ((Complex.normSq (v a₀) ^ m : ℝ) : ℂ)) hc
  simp only [hU] at this
  exact this

include hμ in
lemma dir_moment_gen (y : α → ℝ) (a₀ : α) (m : ℕ) :
    ∫ v, ((Complex.normSq (∑ a, (y a : ℂ) * v a) ^ m : ℝ) : ℂ) ∂μ =
      (((∑ a, y a ^ 2) ^ m : ℝ) : ℂ) * Kmom μ a₀ m := by
  haveI := hμ.1
  by_cases hy : ∑ a, y a ^ 2 = 0
  · have hy0 : ∀ a, y a = 0 := by
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (y b))).mp hy a (Finset.mem_univ a)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [hy0, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, map_zero, hy]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [pow_zero, Complex.ofReal_one, one_mul, Kmom]
    · rw [show (∑ x : α, (0:ℝ) ^ 2) = 0 by simp, zero_pow hm.ne']
      simp
  · set sq := Real.sqrt (∑ a, y a ^ 2) with hsq
    have hpos : 0 < ∑ a, y a ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg (fun a _ => sq_nonneg _)) (Ne.symm hy)
    have hspos : 0 < sq := Real.sqrt_pos.mpr hpos
    have hsq2 : sq ^ 2 = ∑ a, y a ^ 2 := Real.sq_sqrt hpos.le
    set ψ : α → ℝ := fun a => y a / sq with hψ
    have hψ1 : ∑ a, ψ a ^ 2 = 1 := by
      simp only [hψ, div_pow]
      rw [← Finset.sum_div, ← hsq2]
      exact div_self (by positivity)
    have hfun : ∀ v : α → ℂ, ((Complex.normSq (∑ a, (y a : ℂ) * v a) ^ m : ℝ) : ℂ) =
        (((∑ a, y a ^ 2) ^ m : ℝ) : ℂ) * ((Complex.normSq (∑ a, (ψ a : ℂ) * v a) ^ m : ℝ) : ℂ) := by
      intro v
      have h1 : ∑ a, (y a : ℂ) * v a = (sq : ℂ) * ∑ a, (ψ a : ℂ) * v a := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [hψ]
        push_cast
        field_simp
      rw [h1, Complex.normSq_mul, Complex.normSq_ofReal, mul_pow]
      push_cast
      have h3 : (sq * sq : ℝ) = ∑ a, y a ^ 2 := by rw [← pow_two, hsq2]
      have h4 : ((sq : ℂ) * (sq : ℂ)) = ∑ x, ((y x : ℂ)) ^ 2 := by exact_mod_cast h3
      rw [h4]
    simp_rw [hfun]
    rw [MeasureTheory.integral_const_mul, dir_moment μ hμ ψ hψ1 a₀ m]

lemma expand_normSq {ι : Type*} [Fintype ι] [DecidableEq ι] (y : α → ℝ) (v : α → ℂ) :
    ((Complex.normSq (∑ a, (y a : ℂ) * v a) ^ Fintype.card ι : ℝ) : ℂ) =
      ∑ i : ι → α, ∑ j : ι → α, (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * mono i j v := by
  set w := ∑ a, (y a : ℂ) * v a
  push_cast
  rw [← Complex.mul_conj, mul_pow]
  have h1 : w ^ Fintype.card ι = ∑ i : ι → α, ∏ t, ((y (i t) : ℂ) * v (i t)) := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h2 : (starRingEnd ℂ w) ^ Fintype.card ι = ∑ j : ι → α, ∏ t, ((y (j t) : ℂ) * star (v (j t))) := by
    rw [← Finset.card_univ (α := ι), ← Finset.prod_const, map_sum]
    simp_rw [map_mul, Complex.conj_ofReal]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    rfl
  rw [h1, h2, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp only [mono, Finset.prod_mul_distrib]
  ring

end Moment

section MainMoment

variable (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ)

lemma mono_perm_left {ι : Type*} [Fintype ι] (i j : ι → α) (σ : Equiv.Perm ι) :
    mono (i ∘ σ) j = mono i j := by
  funext v
  unfold mono
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp σ (fun t => v (i t))

lemma mono_perm_right {ι : Type*} [Fintype ι] (i j : ι → α) (σ : Equiv.Perm ι) :
    mono i (j ∘ σ) = mono i j := by
  funext v
  unfold mono
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp σ (fun t => star (v (j t)))

include hμ in
theorem moment_main {ι : Type*} [Fintype ι] [DecidableEq ι] (a₀ : α) (i j : ι → α) :
    ∫ v, mono i j v ∂μ = Kmom μ a₀ (Fintype.card ι) * Psym i j := by
  set K := Kmom μ a₀ (Fintype.card ι) with hK
  set W : (ι → α) → (ι → α) → ℂ := fun i j => ∫ v, mono i j v ∂μ - K * Psym i j with hW
  have W1 : ∀ i j, cnt i ≠ cnt j → W i j = 0 := by
    intro i j h
    obtain ⟨a, ha⟩ : ∃ a, cnt i a ≠ cnt j a := by
      by_contra hc; push Not at hc; exact h (funext hc)
    simp only [hW, phase_vanish μ hμ i j a ha, Psym_vanish i j h, mul_zero, sub_zero]
  have W2l : ∀ i j (σ : Equiv.Perm ι), W (i ∘ σ) j = W i j := by
    intro i j σ; simp only [hW, mono_perm_left, Psym_perm_left]
  have W2r : ∀ i j (σ : Equiv.Perm ι), W i (j ∘ σ) = W i j := by
    intro i j σ; simp only [hW, mono_perm_right, Psym_perm_right]
  have Wcl : ∀ i j, cnt i = cnt j → W i j = W i i := by
    intro i j h
    obtain ⟨σ, rfl⟩ := exists_perm_of_cnt i j h
    exact W2r i i σ
  have Wdiag : ∀ i i', cnt i = cnt i' → W i' i' = W i i := by
    intro i i' h
    obtain ⟨σ, rfl⟩ := exists_perm_of_cnt i i' h
    rw [W2l, W2r]
  have Ncl_eq : ∀ i i' : ι → α, cnt i = cnt i' → Ncl i = Ncl i' := by
    intro i i' h; unfold Ncl; rw [h]
  have prod_eq : ∀ (y : α → ℝ) (i j : ι → α), cnt i = cnt j → ∏ t, (y (j t) : ℂ) = ∏ t, (y (i t) : ℂ) := by
    intro y i j h
    obtain ⟨σ, rfl⟩ := exists_perm_of_cnt i j h
    exact Equiv.prod_comp σ (fun t => (y (i t) : ℂ))
  -- the quadratic identity
  have W3 : ∀ y : α → ℝ, ∑ i : ι → α, ∑ j : ι → α, (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * W i j = 0 := by
    intro y
    have hA : ∑ i : ι → α, ∑ j : ι → α, (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * ∫ v, mono i j v ∂μ =
        (((∑ a, y a ^ 2) ^ Fintype.card ι : ℝ) : ℂ) * K := by
      rw [← dir_moment_gen μ hμ y a₀ (Fintype.card ι)]
      simp_rw [expand_normSq (ι := ι) y]
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl; intro i _
        rw [integral_finset_sum]
        · apply Finset.sum_congr rfl; intro j _
          rw [MeasureTheory.integral_const_mul]
        · intro j _; exact (mono_integrable μ hμ i j).const_mul _
      · intro i _
        exact integrable_finset_sum _ (fun j _ => (mono_integrable μ hμ i j).const_mul _)
    have hB : ∑ i : ι → α, ∑ j : ι → α, (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * (K * Psym i j) =
        (((∑ a, y a ^ 2) ^ Fintype.card ι : ℝ) : ℂ) * K := by
      have := Psym_quad (ι := ι) (fun a => (y a : ℂ))
      calc _ = K * ∑ i : ι → α, ∑ j : ι → α, (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * Psym i j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = _ := by rw [this]; push_cast; ring
    simp only [hW, mul_sub]
    rw [show (∑ i : ι → α, ∑ j : ι → α, ((∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * ∫ v, mono i j v ∂μ -
        (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * (K * Psym i j))) =
        (∑ i : ι → α, ∑ j : ι → α, (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * ∫ v, mono i j v ∂μ) -
        (∑ i : ι → α, ∑ j : ι → α, (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * (K * Psym i j)) by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; rw [← Finset.sum_sub_distrib]]
    rw [hA, hB, sub_self]
  -- reduce to the diagonal
  have W4 : ∀ y : α → ℝ, ∑ i : ι → α, ((Ncl i : ℕ) : ℂ) * (∏ t, (y (i t) : ℂ)) ^ 2 * W i i = 0 := by
    intro y
    rw [← W3 y]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => cnt j = cnt i)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ cnt j = cnt i),
        (∏ t, (y (i t) : ℂ)) * (∏ t, (y (j t) : ℂ)) * W i j = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      rw [W1 i j (fun h => (Finset.mem_filter.mp hj).2 h.symm), mul_zero]
    rw [h2, add_zero]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [prod_eq y i j (Finset.mem_filter.mp hj).2.symm, Wcl i j (Finset.mem_filter.mp hj).2.symm])]
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold Ncl
    ring
  have hre : ∀ i : ι → α, ((Ncl i : ℕ) : ℝ) * (W i i).re = 0 := by
    apply poly_lemma
    · intro i i' h; rw [Ncl_eq i i' h, Wdiag i i' h]
    · intro y
      have := congrArg Complex.re (W4 y)
      rw [Complex.re_sum, Complex.zero_re] at this
      rw [← this]
      apply Finset.sum_congr rfl; intro i _
      rw [← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul]
      rw [Finset.prod_pow]
      ring
  have him : ∀ i : ι → α, ((Ncl i : ℕ) : ℝ) * (W i i).im = 0 := by
    apply poly_lemma
    · intro i i' h; rw [Ncl_eq i i' h, Wdiag i i' h]
    · intro y
      have := congrArg Complex.im (W4 y)
      rw [Complex.im_sum, Complex.zero_im] at this
      rw [← this]
      apply Finset.sum_congr rfl; intro i _
      rw [← Complex.ofReal_prod, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.im_ofReal_mul]
      rw [Finset.prod_pow]
      ring
  have hWii : ∀ i, W i i = 0 := by
    intro i
    have hN : ((Ncl i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Ncl_pos i).ne'
    apply Complex.ext
    · exact (mul_eq_zero.mp (hre i)).resolve_left hN
    · exact (mul_eq_zero.mp (him i)).resolve_left hN
  have hWij : W i j = 0 := by
    by_cases h : cnt i = cnt j
    · rw [Wcl i j h, hWii]
    · exact W1 i j h
  simp only [hW] at hWij
  exact sub_eq_zero.mp hWij

end MainMoment

section Kval

variable (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ)

include hμ in
lemma Kmom_val [Nonempty α] (a₀ : α) (m : ℕ) :
    Kmom μ a₀ m = ((Fintype.card (Sym α m) : ℕ) : ℂ)⁻¹ := by
  haveI := hμ.1
  have hsum : ∑ i : Fin m → α, ∫ v, mono i i v ∂μ = 1 := by
    rw [← integral_finset_sum _ (fun i _ => mono_integrable μ hμ i i)]
    have : ∀ᵐ v ∂μ, ∑ i : Fin m → α, mono i i v = 1 := by
      filter_upwards [hμ.2.1] with v hv
      unfold mono
      rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
        (f := fun _ a => v a * star (v a))]
      have h1 : ∑ a, v a * (starRingEnd ℂ) (v a) = 1 := by
        unfold IsUnitVec at hv
        have : ∀ a, v a * (starRingEnd ℂ) (v a) = ((‖v a‖ ^ 2 : ℝ) : ℂ) := by
          intro a
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [this]
        rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp only [Complex.star_def]
      rw [h1, one_pow]
    rw [integral_congr_ae this]
    simp
  have hK : ∀ i : Fin m → α, ∫ v, mono i i v ∂μ = Kmom μ a₀ m * Psym i i := by
    intro i
    have := moment_main μ hμ (ι := Fin m) a₀ i i
    rwa [Fintype.card_fin] at this
  simp_rw [hK] at hsum
  rw [← Finset.mul_sum] at hsum
  have hP : ∑ i : Fin m → α, Psym i i = ((Fintype.card (Sym α m) : ℕ) : ℂ) := by
    have := sum_inv_Ncl (α := α) (ι := Fin m)
    rw [Fintype.card_fin] at this
    rw [← this]
    apply Finset.sum_congr rfl; intro i _
    have h1 := Ncl_Psym i
    have hN : ((Ncl i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Ncl_pos i).ne'
    field_simp
    rw [mul_comm]; exact h1
  rw [hP] at hsum
  have hc : ((Fintype.card (Sym α m) : ℕ) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (Sym α m) := by
      rw [Sym.card_sym_eq_choose]
      apply Nat.choose_pos
      have : 0 < Fintype.card α := Fintype.card_pos
      omega
    exact_mod_cast this.ne'
  exact eq_inv_of_mul_eq_one_left hsum

end Kval

section RU

variable {n : ℕ}

/-- `⊗_{t ∈ U} 𝟙 ⊗ ⊗_{t ∉ U} |φ⟩⟨φ|`. -/
def RU (U : Finset (Fin n)) (φ : α → ℂ) : Matrix (Fin n → α) (Fin n → α) ℂ :=
  Matrix.of fun i i' => ∏ t, (if t ∈ U then (if i t = i' t then (1 : ℂ) else 0) else φ (i t) * star (φ (i' t)))

lemma RU_apply_eq (U : Finset (Fin n)) (φ : α → ℂ) (i i' : Fin n → α) :
    RU U φ i i' = (if ∀ t ∈ U, i t = i' t then (1 : ℂ) else 0) *
      mono (ι := {t : Fin n // t ∉ U}) (fun s => i s.1) (fun s => i' s.1) φ := by
  unfold RU mono
  rw [Matrix.of_apply, Finset.prod_ite]
  congr 1
  · rw [Finset.prod_boole]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [Finset.prod_subtype (Finset.univ.filter (fun t => t ∉ U)) (p := fun t => t ∉ U)]
    intro x; simp

lemma ofSubtype_symm_apply (U : Finset (Fin n)) (σ : Equiv.Perm {t : Fin n // t ∉ U}) (t : Fin n) :
    (Equiv.Perm.ofSubtype (p := fun t : Fin n => t ∉ U) σ).symm t = Equiv.Perm.ofSubtype (p := fun t : Fin n => t ∉ U) σ.symm t := by
  rw [← Equiv.Perm.inv_def, ← map_inv]
  rfl

lemma cond_iff (U : Finset (Fin n)) (σ : Equiv.Perm {t : Fin n // t ∉ U}) (i i' : Fin n → α) :
    i = i' ∘ (Equiv.Perm.ofSubtype (p := fun t : Fin n => t ∉ U) σ).symm ↔
      (∀ t ∈ U, i t = i' t) ∧ (fun s : {t : Fin n // t ∉ U} => i s.1) = (fun s => i' s.1) ∘ σ.symm := by
  constructor
  · intro h
    refine ⟨fun t ht => ?_, ?_⟩
    · have := congrFun h t
      rw [this]; simp only [Function.comp]
      rw [ofSubtype_symm_apply, Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun t : Fin n => t ∉ U) _ (by simpa using ht)]
    · funext s
      have := congrFun h s.1
      rw [this]; simp only [Function.comp]
      rw [ofSubtype_symm_apply, Equiv.Perm.ofSubtype_apply_of_mem (p := fun t : Fin n => t ∉ U) _ s.2]
  · rintro ⟨h1, h2⟩
    funext t
    simp only [Function.comp]
    rw [ofSubtype_symm_apply]
    by_cases ht : t ∈ U
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun t : Fin n => t ∉ U) _ (by simpa using ht)]
      exact h1 t ht
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun t : Fin n => t ∉ U) _ ht]
      have := congrFun h2 ⟨t, ht⟩
      simpa using this

variable (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ)

include hμ in
lemma RU_integrable (U : Finset (Fin n)) (i i' : Fin n → α) :
    Integrable (fun φ => RU U φ i i') μ := by
  simp_rw [RU_apply_eq]
  exact (mono_integrable μ hμ _ _).const_mul _

include hμ in
lemma matInt_RU [Nonempty α] (U : Finset (Fin n)) :
    matInt μ (RU U) = ((((Fintype.card (Sym α (Fintype.card {t : Fin n // t ∉ U})) : ℕ) : ℂ)⁻¹ *
      (((Fintype.card {t : Fin n // t ∉ U}).factorial : ℕ) : ℂ)⁻¹)) •
      ∑ σ : Equiv.Perm {t : Fin n // t ∉ U}, permMat (Equiv.Perm.ofSubtype (p := fun t : Fin n => t ∉ U) σ) := by
  ext i i'
  simp only [matInt, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, permMat]
  simp_rw [RU_apply_eq]
  rw [MeasureTheory.integral_const_mul]
  have hm := moment_main μ hμ (Classical.arbitrary α) (fun s : {t : Fin n // t ∉ U} => i s.1) (fun s => i' s.1)
  rw [hm, Kmom_val μ hμ]
  · simp only [Psym]
    rw [Finset.sum_boole]
    have hset : (Finset.univ.filter (fun σ : Equiv.Perm {t : Fin n // t ∉ U} =>
        i = i' ∘ (Equiv.Perm.ofSubtype (p := fun t : Fin n => t ∉ U) σ).symm)) =
        if (∀ t ∈ U, i t = i' t) then Finset.univ.filter (fun σ : Equiv.Perm {t : Fin n // t ∉ U} =>
          (fun s : {t : Fin n // t ∉ U} => i s.1) = (fun s => i' s.1) ∘ σ.symm) else ∅ := by
      split_ifs with hA
      · ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [cond_iff]
        exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
      · ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [cond_iff]; exact fun h => hA h.1
    rw [hset]
    split_ifs with hA
    · ring
    · simp

end RU

section Absorb

variable {n : ℕ}

lemma permMat_mul_gen (σ π : Equiv.Perm (Fin n)) :
    (permMat (σ * π) : Matrix (Fin n → α) (Fin n → α) ℂ) = permMat σ * permMat π := by
  ext i j
  simp only [permMat, Matrix.of_apply, mul_apply]
  rw [Finset.sum_eq_single (j ∘ π.symm)]
  · rw [if_pos rfl, mul_one]
    have : j ∘ ⇑(σ * π).symm = (j ∘ ⇑π.symm) ∘ ⇑σ.symm := by
      funext t; simp only [Function.comp, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    rw [this]
  · intro l _ hl
    rw [if_neg (fun h => hl h), mul_zero]
  · simp

lemma permMat_mul_symProj (g : Equiv.Perm (Fin n)) :
    (permMat g : Matrix (Fin n → α) (Fin n → α) ℂ) * symProj α n = symProj α n := by
  unfold symProj
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  simp_rw [← permMat_mul_gen]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun π => rfl)

lemma symProj_mul_permMat (g : Equiv.Perm (Fin n)) :
    symProj α n * (permMat g : Matrix (Fin n → α) (Fin n → α) ℂ) = symProj α n := by
  unfold symProj
  rw [Matrix.smul_mul, Finset.sum_mul]
  congr 1
  simp_rw [← permMat_mul_gen]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun π => rfl)

variable (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ)

include hμ in
lemma RU_symProj [Nonempty α] (U : Finset (Fin n)) :
    matInt μ (RU U) * symProj α n =
      (((Fintype.card (Sym α (n - U.card)) : ℕ) : ℂ)⁻¹) • symProj α n ∧
    symProj α n * matInt μ (RU U) =
      (((Fintype.card (Sym α (n - U.card)) : ℕ) : ℂ)⁻¹) • symProj α n := by
  have hcard : Fintype.card {t : Fin n // t ∉ U} = n - U.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hfact : (((Fintype.card {t : Fin n // t ∉ U}).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [matInt_RU μ hμ U]
  constructor
  · rw [Matrix.smul_mul, Finset.sum_mul]
    simp_rw [permMat_mul_symProj]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_assoc, inv_mul_cancel₀ hfact, mul_one, hcard]
  · rw [Matrix.mul_smul, Finset.mul_sum]
    simp_rw [symProj_mul_permMat]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_assoc, inv_mul_cancel₀ hfact, mul_one, hcard]

end Absorb

section Decomp

variable {n k : ℕ}

/-- The index equivalence underlying `siteSplit`. -/
def εs (hkn : k ≤ n) : Fin n ≃ Fin k ⊕ Fin (n - k) :=
  (finCongr (by omega : n = k + (n - k))).trans finSumFinEquiv.symm

lemma siteSplit_fst' (hkn : k ≤ n) (q : Fin n → α) :
    (siteSplit α k n hkn q).1 = fun s => q ((εs hkn).symm (Sum.inl s)) := rfl

lemma siteSplit_snd' (hkn : k ≤ n) (q : Fin n → α) :
    (siteSplit α k n hkn q).2 = fun s => q ((εs hkn).symm (Sum.inr s)) := rfl

/-- Embedding of the first block. -/
def embF (hkn : k ≤ n) : Fin k ↪ Fin n := ⟨fun s => (εs hkn).symm (Sum.inl s), fun a b h => by
  have := (εs hkn).symm.injective h
  exact Sum.inl_injective this⟩

lemma kronSites_apply (hkn : k ≤ n) (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (Y : Matrix (Fin (n - k) → α) (Fin (n - k) → α) ℂ) (i i' : Fin n → α) :
    kronSites hkn X Y i i' = X (siteSplit α k n hkn i).1 (siteSplit α k n hkn i').1 *
      Y (siteSplit α k n hkn i).2 (siteSplit α k n hkn i').2 := by
  simp [kronSites, reindex_apply, submatrix_apply, kroneckerMap_apply]

lemma prod_split (hkn : k ≤ n) (f : Fin n → ℂ) :
    ∏ t, f t = (∏ s : Fin k, f ((εs hkn).symm (Sum.inl s))) * ∏ s : Fin (n - k), f ((εs hkn).symm (Sum.inr s)) := by
  rw [← Equiv.prod_comp (εs hkn).symm, Fintype.prod_sum_type]

lemma expand_one_sub (S : Finset (Fin k)) (δ p : Fin k → ℂ) :
    ∏ s, (if s ∈ S then δ s - p s else p s) =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card * ∏ s, (if s ∈ S \ T then δ s else p s) := by
  rw [Finset.prod_ite]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h1 : ∏ s ∈ S, (δ s - p s) = ∑ T ∈ S.powerset, (∏ s ∈ T, (-p s)) * ∏ s ∈ S \ T, δ s := by
    rw [← Finset.prod_add]
    apply Finset.prod_congr rfl; intro s _; ring
  rw [h1, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powerset] at hT
  rw [Finset.prod_neg, Finset.prod_ite]
  have e1 : Finset.univ.filter (fun s => s ∈ S \ T) = S \ T := by ext s; simp
  have e2 : Finset.univ.filter (fun s => ¬ s ∈ S \ T) = T ∪ Finset.univ.filter (fun s => ¬ s ∈ S) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · intro h; by_cases hs : s ∈ S
      · left; by_contra ht; exact h ⟨hs, ht⟩
      · right; exact hs
    · rintro (h | h)
      · intro h'; exact h'.2 h
      · intro h'; exact h h'.1
  rw [e1, e2, Finset.prod_union]
  · ring
  · rw [Finset.disjoint_left]
    intro s hs hs'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'
    exact hs' (hT hs)

end Decomp

section Decomp2

variable {n k : ℕ}

lemma mem_map_embF_inl (hkn : k ≤ n) (A : Finset (Fin k)) (s : Fin k) :
    (εs hkn).symm (Sum.inl s) ∈ A.map (embF hkn) ↔ s ∈ A := by
  rw [show (εs hkn).symm (Sum.inl s) = embF hkn s from rfl, Finset.mem_map' (embF hkn)]

lemma not_mem_map_embF_inr (hkn : k ≤ n) (A : Finset (Fin k)) (s : Fin (n - k)) :
    (εs hkn).symm (Sum.inr s) ∉ A.map (embF hkn) := by
  intro h
  rw [Finset.mem_map] at h
  obtain ⟨a, _, ha⟩ := h
  have := (εs hkn).symm.injective ha
  exact Sum.inl_ne_inr this

lemma card_map_sdiff (hkn : k ≤ n) (S T : Finset (Fin k)) (hT : T ⊆ S) :
    ((S \ T).map (embF hkn)).card = S.card - T.card := by
  rw [Finset.card_map, Finset.card_sdiff_of_subset hT]

lemma integrand_decomp (j : ℕ) (hkn : k ≤ n) (φ : α → ℂ) :
    kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∑ T ∈ S.powerset,
        ((-1 : ℂ) ^ T.card) • RU ((S \ T).map (embF hkn)) φ := by
  ext i i'
  rw [kronSites_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [defectProj, Matrix.sum_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Matrix.of_apply, tpow, siteSplit_fst', siteSplit_snd']
  have hS := expand_one_sub S (fun s => if i ((εs hkn).symm (Sum.inl s)) = i' ((εs hkn).symm (Sum.inl s)) then (1 : ℂ) else 0)
    (fun s => φ (i ((εs hkn).symm (Sum.inl s))) * star (φ (i' ((εs hkn).symm (Sum.inl s)))))
  have hL : ∏ t : Fin k, (if t ∈ S then (1 - proj φ) (i ((εs hkn).symm (Sum.inl t))) (i' ((εs hkn).symm (Sum.inl t)))
      else proj φ (i ((εs hkn).symm (Sum.inl t))) (i' ((εs hkn).symm (Sum.inl t)))) =
      ∏ s, (if s ∈ S then (if i ((εs hkn).symm (Sum.inl s)) = i' ((εs hkn).symm (Sum.inl s)) then (1 : ℂ) else 0) -
        φ (i ((εs hkn).symm (Sum.inl s))) * star (φ (i' ((εs hkn).symm (Sum.inl s))))
        else φ (i ((εs hkn).symm (Sum.inl s))) * star (φ (i' ((εs hkn).symm (Sum.inl s))))) := by
    apply Finset.prod_congr rfl; intro s _
    simp only [Matrix.sub_apply, one_apply, proj, vecMulVec_apply, Pi.star_apply]
  rw [hL, hS, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  simp only [RU, Matrix.of_apply]
  rw [prod_split hkn]
  simp only [mem_map_embF_inl, if_neg (not_mem_map_embF_inr hkn _ _), proj, vecMulVec_apply, Pi.star_apply]
  ring

end Decomp2

section Coef

/-- `f(m) = 1 / C(E+1+m, m)`. -/
noncomputable def fE (E m : ℕ) : ℝ := ((Nat.choose (E + 1 + m) m : ℕ) : ℝ)⁻¹

noncomputable def GE (E j a : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (j + 1), (Nat.choose j t : ℝ) * (-1) ^ t * fE E (a + t)

lemma GE_succ (E j a : ℕ) : GE E (j + 1) a = GE E j a - GE E j (a + 1) := by
  unfold GE
  rw [Finset.sum_range_succ' _ (j + 1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ (fun t => (Nat.choose j (t + 1) : ℝ) * (-1) ^ (t + 1) * fE E (a + (t + 1))),
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (fun t => (Nat.choose j t : ℝ) * (-1) ^ t * fE E (a + t))]
  have h1 : ∀ t ∈ Finset.range (j + 1), (Nat.choose j t : ℝ) * (-1) ^ (t + 1) * fE E (a + (t + 1)) =
      -((Nat.choose j t : ℝ) * (-1) ^ t * fE E (a + 1 + t)) := by
    intro t _; rw [show a + (t + 1) = a + 1 + t by ring]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, add_zero, Nat.choose_succ_succ]
  ring

lemma fE_eq (E m : ℕ) : fE E m = (m.factorial : ℝ) * (E + 1).factorial / (E + 1 + m).factorial := by
  unfold fE
  rw [Nat.cast_choose ℝ (by omega : m ≤ E + 1 + m), show E + 1 + m - m = E + 1 by omega, inv_div]

end Coef

section Coef2

lemma GE_closed (E j : ℕ) : ∀ a : ℕ, GE E j a =
    (E + 1 : ℝ) * a.factorial * (E + j).factorial / (a + j + E + 1).factorial := by
  induction j with
  | zero =>
    intro a
    simp only [GE, zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      pow_zero, one_mul, add_zero, fE_eq]
    rw [show E + 1 + a = a + E + 1 by ring, Nat.factorial_succ E]
    push_cast; ring
  | succ j ih =>
    intro a
    rw [GE_succ, ih a, ih (a + 1)]
    rw [show a + 1 + j + E + 1 = (a + j + E + 1) + 1 by ring, show a + (j + 1) + E + 1 = (a + j + E + 1) + 1 by ring,
      show E + (j + 1) = (E + j) + 1 by ring]
    rw [Nat.factorial_succ (a + j + E + 1), Nat.factorial_succ a, Nat.factorial_succ (E + j)]
    have h1 : ((a + j + E + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

end Coef2

section Coef3

lemma coef_identity (D n j : ℕ) (hD : 1 ≤ D) (hjn : j ≤ n) :
    ∑ t ∈ Finset.range (j + 1), (Nat.choose j t : ℝ) * (-1) ^ t *
      ((Nat.choose (D + (n - j + t) - 1) (n - j + t) : ℕ) : ℝ)⁻¹ =
    1 / (symDim D n : ℝ) * (1 / (Nat.choose n j : ℝ)) * (Nat.choose (D + j - 2) j : ℝ) := by
  rcases Nat.lt_or_ge D 2 with hD2 | hD2
  · -- D = 1
    have hD1 : D = 1 := by omega
    subst hD1
    have h1 : ∀ t, ((Nat.choose (1 + (n - j + t) - 1) (n - j + t) : ℕ) : ℝ)⁻¹ = 1 := by
      intro t; rw [show 1 + (n - j + t) - 1 = n - j + t by omega, Nat.choose_self]; simp
    simp_rw [h1, mul_one]
    have halt := Int.alternating_sum_range_choose (n := j)
    have halt' : ∑ t ∈ Finset.range (j + 1), (Nat.choose j t : ℝ) * (-1) ^ t = if j = 0 then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) halt
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at this
      rw [show (∑ t ∈ Finset.range (j + 1), (Nat.choose j t : ℝ) * (-1) ^ t) =
          ∑ t ∈ Finset.range (j + 1), (-1) ^ t * (Nat.choose j t : ℝ) from
        Finset.sum_congr rfl (fun t _ => by ring), this]
      split_ifs <;> simp
    rw [halt']
    unfold symDim
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj; simp
    · rw [if_neg hj.ne', show 1 + j - 2 = j - 1 by omega, Nat.choose_eq_zero_of_lt (show j - 1 < j by omega)]
      simp
  · obtain ⟨E, rfl⟩ : ∃ E, D = E + 2 := ⟨D - 2, by omega⟩
    have h1 : ∀ t, ((Nat.choose (E + 2 + (n - j + t) - 1) (n - j + t) : ℕ) : ℝ)⁻¹ = fE E (n - j + t) := by
      intro t; unfold fE; rw [show E + 2 + (n - j + t) - 1 = E + 1 + (n - j + t) by omega]
    simp_rw [h1]
    have h2 := GE_closed E j (n - j)
    unfold GE at h2
    rw [h2, show n - j + j + E + 1 = n + E + 1 by omega]
    unfold symDim
    rw [show n + (E + 2) - 1 = n + E + 1 by omega, show E + 2 - 1 = E + 1 by omega,
      show E + 2 + j - 2 = E + j by omega]
    rw [Nat.cast_choose ℝ (by omega : E + 1 ≤ n + E + 1), Nat.cast_choose ℝ hjn,
      Nat.cast_choose ℝ (by omega : j ≤ E + j), show n + E + 1 - (E + 1) = n by omega,
      show E + j - j = E by omega]
    rw [Nat.factorial_succ E]
    have : ((n - j).factorial : ℝ) ≠ 0 := by positivity
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    have : (E.factorial : ℝ) ≠ 0 := by positivity
    have : ((n + E + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

end Coef3

section Final

variable {n k : ℕ}

lemma matInt_decomp (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ) (j : ℕ) (hkn : k ≤ n) :
    matInt μ (fun φ => kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ))) =
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∑ T ∈ S.powerset,
        ((-1 : ℂ) ^ T.card) • matInt μ (RU ((S \ T).map (embF hkn))) := by
  simp_rw [integrand_decomp j hkn]
  ext i i'
  simp only [matInt, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl; intro S _
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl; intro T _
      rw [MeasureTheory.integral_const_mul]
    · intro T _; exact (RU_integrable μ hμ _ i i').const_mul _
  · intro S _
    exact integrable_finset_sum _ (fun T _ => (RU_integrable μ hμ _ i i').const_mul _)

theorem lemma1_main [Nonempty α] (j : ℕ) (hjk : j ≤ k) (hkn : k ≤ n) (μ : Measure (α → ℂ))
    (hμ : IsUniformPure μ) :
    matInt μ (fun φ => kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ))) * symProj α n =
      (((1 / (symDim (Fintype.card α) n : ℝ)) * ((Nat.choose k j : ℝ) / Nat.choose n j) *
        (Nat.choose (Fintype.card α + j - 2) j : ℝ) : ℝ) : ℂ) • symProj α n ∧
    symProj α n * matInt μ (fun φ => kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ))) =
      (((1 / (symDim (Fintype.card α) n : ℝ)) * ((Nat.choose k j : ℝ) / Nat.choose n j) *
        (Nat.choose (Fintype.card α + j - 2) j : ℝ) : ℝ) : ℂ) • symProj α n := by
  set D := Fintype.card α with hD
  have hD1 : 1 ≤ D := Fintype.card_pos
  -- the coefficient
  have hcoef : ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∑ T ∈ S.powerset,
      ((-1 : ℂ) ^ T.card) * (((Fintype.card (Sym α (n - ((S \ T).map (embF hkn)).card)) : ℕ) : ℂ))⁻¹ =
      (((1 / (symDim D n : ℝ)) * ((Nat.choose k j : ℝ) / Nat.choose n j) *
        (Nat.choose (D + j - 2) j : ℝ) : ℝ) : ℂ) := by
    have h1 : ∀ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∑ T ∈ S.powerset,
        ((-1 : ℂ) ^ T.card) * (((Fintype.card (Sym α (n - ((S \ T).map (embF hkn)).card)) : ℕ) : ℂ))⁻¹ =
        ((∑ t ∈ Finset.range (j + 1), (Nat.choose j t : ℝ) * (-1) ^ t *
          ((Nat.choose (D + (n - j + t) - 1) (n - j + t) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have h2 : ∀ T ∈ S.powerset, ((-1 : ℂ) ^ T.card) *
          (((Fintype.card (Sym α (n - ((S \ T).map (embF hkn)).card)) : ℕ) : ℂ))⁻¹ =
          (fun t : ℕ => ((-1 : ℂ) ^ t) * (((Nat.choose (D + (n - j + t) - 1) (n - j + t) : ℕ) : ℂ))⁻¹) T.card := by
        intro T hT
        rw [Finset.mem_powerset] at hT
        simp only
        rw [card_map_sdiff hkn S T hT, hS.2, Sym.card_sym_eq_choose, ← hD]
        have hTj : T.card ≤ j := hS.2 ▸ Finset.card_le_card hT
        rw [show n - (j - T.card) = n - j + T.card by omega,
          show D + (n - j + T.card) - 1 = D + (n - j + T.card) - 1 from rfl]
      rw [Finset.sum_congr rfl h2,
        Finset.sum_powerset_apply_card (fun t : ℕ => ((-1 : ℂ) ^ t) *
          (((Nat.choose (D + (n - j + t) - 1) (n - j + t) : ℕ) : ℂ))⁻¹) (x := S), hS.2]
      push_cast
      apply Finset.sum_congr rfl; intro t _
      rw [nsmul_eq_mul]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, coef_identity D n j hD1 (hjk.trans hkn)]
    push_cast
    ring
  rw [matInt_decomp μ hμ j hkn]
  constructor
  · rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul, Matrix.smul_mul, (RU_symProj μ hμ _).1, smul_smul]
    rw [← hcoef, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.sum_smul]
  · rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Matrix.mul_smul, (RU_symProj μ hμ _).2, smul_smul]
    rw [← hcoef, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro S _
    rw [Finset.sum_smul]

end Final

end L1Aux


namespace L2Aux

open L1Aux

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma symProj_mulVec_sym {n : ℕ} (Ψ : (Fin n → α) → ℂ) (hsym : IsSymVec Ψ) : symProj α n *ᵥ Ψ = Ψ := by
  unfold symProj
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  have hs : ∀ π : Equiv.Perm (Fin n), (permMat π : Matrix (Fin n → α) (Fin n → α) ℂ) *ᵥ Ψ = Ψ := hsym
  simp_rw [hs]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

lemma symProj_proj {n : ℕ} (Ψ : (Fin n → α) → ℂ) (hsym : IsSymVec Ψ) : symProj α n * proj Ψ = proj Ψ := by
  unfold proj
  rw [Matrix.mul_vecMulVec, symProj_mulVec_sym Ψ hsym]

lemma symProj_conjTranspose {n : ℕ} : (symProj α n)ᴴ = symProj α n := by
  unfold symProj
  rw [conjTranspose_smul, conjTranspose_sum, star_inv₀, star_natCast]
  congr 1
  have h : ∀ π : Equiv.Perm (Fin n), (permMat π : Matrix (Fin n → α) (Fin n → α) ℂ)ᴴ = permMat π⁻¹ := by
    intro π
    ext i j
    simp only [conjTranspose_apply, permMat, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · simp
    · exfalso; apply h2; rw [h1]; funext t; simp [Equiv.Perm.inv_def]
    · exfalso; apply h1; rw [h2]; funext t; simp [Equiv.Perm.inv_def]
    · simp
  simp_rw [h]
  exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun π => rfl)

lemma proj_symProj {n : ℕ} (Ψ : (Fin n → α) → ℂ) (hsym : IsSymVec Ψ) : proj Ψ * symProj α n = proj Ψ := by
  have := congrArg Matrix.conjTranspose (symProj_proj Ψ hsym)
  rw [conjTranspose_mul, symProj_conjTranspose] at this
  have hp : (proj Ψ)ᴴ = proj Ψ := by unfold proj; rw [conjTranspose_vecMulVec, star_star]
  rwa [hp] at this

section Trace

variable {n k : ℕ}

lemma ptraceLast_apply (hkn : k ≤ n) (M : Matrix (Fin n → α) (Fin n → α) ℂ) (i j : Fin k → α) :
    ptraceLast hkn M i j = ∑ x, M ((siteSplit α k n hkn).symm (i, x)) ((siteSplit α k n hkn).symm (j, x)) := by
  simp [ptraceLast, ptraceR, reindex_apply, submatrix_apply]

lemma sum_split (hkn : k ≤ n) (f : (Fin n → α) → ℂ) :
    ∑ p, f p = ∑ l : Fin k → α, ∑ x : Fin (n - k) → α, f ((siteSplit α k n hkn).symm (l, x)) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (siteSplit α k n hkn).symm]

lemma pointwise_left (hkn : k ≤ n) (A : Matrix (Fin k → α) (Fin k → α) ℂ) (φ : α → ℂ)
    (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) (i j : Fin k → α) :
    ∑ y : Fin (n - k) → α, ∑ p : Fin n → α,
      kronSites hkn A (tpow (n - k) (proj φ)) ((siteSplit α k n hkn).symm (i, y)) p *
        Ψ p ((siteSplit α k n hkn).symm (j, y)) = (A * postsel hkn Ψ φ) i j := by
  simp_rw [sum_split hkn (fun p => kronSites hkn A (tpow (n - k) (proj φ)) _ p * _)]
  simp only [kronSites_apply, Equiv.apply_symm_apply, mul_apply, postsel, Matrix.of_apply, tpow, proj,
    vecMulVec_apply, Pi.star_apply, vtpow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.prod_mul_distrib, star_prod]
  ring

lemma pointwise_right (hkn : k ≤ n) (A : Matrix (Fin k → α) (Fin k → α) ℂ) (φ : α → ℂ)
    (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) (i j : Fin k → α) :
    ∑ y : Fin (n - k) → α, ∑ p : Fin n → α,
      Ψ ((siteSplit α k n hkn).symm (i, y)) p *
        kronSites hkn A (tpow (n - k) (proj φ)) p ((siteSplit α k n hkn).symm (j, y)) =
      (postsel hkn Ψ φ * A) i j := by
  simp_rw [sum_split hkn (fun p => Ψ _ p * kronSites hkn A (tpow (n - k) (proj φ)) p _)]
  simp only [kronSites_apply, Equiv.apply_symm_apply, mul_apply, postsel, Matrix.of_apply, tpow, proj,
    vecMulVec_apply, Pi.star_apply, vtpow]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.prod_mul_distrib, star_prod]
  ring

end Trace

section Lemma2

variable {n k : ℕ}

lemma ptraceLast_smul (hkn : k ≤ n) (c : ℂ) (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    ptraceLast hkn (c • M) = c • ptraceLast hkn M := by
  ext i j; simp only [ptraceLast_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma trace_left (μ : Measure (α → ℂ)) (hkn : k ≤ n) (A : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ)
    (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ)
    (hint : ∀ q p, Integrable (fun φ => kronSites hkn (A φ) (tpow (n - k) (proj φ)) q p) μ) :
    matInt μ (fun φ => A φ * postsel hkn Ψ φ) =
      ptraceLast hkn (matInt μ (fun φ => kronSites hkn (A φ) (tpow (n - k) (proj φ))) * Ψ) := by
  ext i j
  rw [ptraceLast_apply]
  have hL : matInt μ (fun φ => A φ * postsel hkn Ψ φ) i j = ∫ φ, (A φ * postsel hkn Ψ φ) i j ∂μ := rfl
  have hR : ∀ y : Fin (n - k) → α, (matInt μ (fun φ => kronSites hkn (A φ) (tpow (n - k) (proj φ))) * Ψ)
      ((siteSplit α k n hkn).symm (i, y)) ((siteSplit α k n hkn).symm (j, y)) =
      ∑ p, (∫ φ, kronSites hkn (A φ) (tpow (n - k) (proj φ)) ((siteSplit α k n hkn).symm (i, y)) p ∂μ) *
        Ψ p ((siteSplit α k n hkn).symm (j, y)) := fun y => rfl
  rw [hL, Finset.sum_congr rfl (fun y _ => hR y)]
  have key : ∀ φ, (A φ * postsel hkn Ψ φ) i j = ∑ y : Fin (n - k) → α, ∑ p : Fin n → α,
      kronSites hkn (A φ) (tpow (n - k) (proj φ)) ((siteSplit α k n hkn).symm (i, y)) p *
        Ψ p ((siteSplit α k n hkn).symm (j, y)) := fun φ => (pointwise_left hkn (A φ) φ Ψ i j).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall key)]
  rw [integral_finset_sum _ (fun y _ => integrable_finset_sum _ (fun p _ => (hint _ _).mul_const _))]
  apply Finset.sum_congr rfl; intro y _
  rw [integral_finset_sum _ (fun p _ => (hint _ _).mul_const _)]
  apply Finset.sum_congr rfl; intro p _
  rw [integral_mul_const]

lemma trace_right (μ : Measure (α → ℂ)) (hkn : k ≤ n) (A : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ)
    (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ)
    (hint : ∀ q p, Integrable (fun φ => kronSites hkn (A φ) (tpow (n - k) (proj φ)) q p) μ) :
    matInt μ (fun φ => postsel hkn Ψ φ * A φ) =
      ptraceLast hkn (Ψ * matInt μ (fun φ => kronSites hkn (A φ) (tpow (n - k) (proj φ)))) := by
  ext i j
  rw [ptraceLast_apply]
  have hL : matInt μ (fun φ => postsel hkn Ψ φ * A φ) i j = ∫ φ, (postsel hkn Ψ φ * A φ) i j ∂μ := rfl
  have hR : ∀ y : Fin (n - k) → α, (Ψ * matInt μ (fun φ => kronSites hkn (A φ) (tpow (n - k) (proj φ))))
      ((siteSplit α k n hkn).symm (i, y)) ((siteSplit α k n hkn).symm (j, y)) =
      ∑ p, Ψ ((siteSplit α k n hkn).symm (i, y)) p *
        (∫ φ, kronSites hkn (A φ) (tpow (n - k) (proj φ)) p ((siteSplit α k n hkn).symm (j, y)) ∂μ) :=
    fun y => rfl
  rw [hL, Finset.sum_congr rfl (fun y _ => hR y)]
  have key : ∀ φ, (postsel hkn Ψ φ * A φ) i j = ∑ y : Fin (n - k) → α, ∑ p : Fin n → α,
      Ψ ((siteSplit α k n hkn).symm (i, y)) p *
        kronSites hkn (A φ) (tpow (n - k) (proj φ)) p ((siteSplit α k n hkn).symm (j, y)) :=
    fun φ => (pointwise_right hkn (A φ) φ Ψ i j).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall key)]
  rw [integral_finset_sum _ (fun y _ => integrable_finset_sum _ (fun p _ => (hint _ _).const_mul _))]
  apply Finset.sum_congr rfl; intro y _
  rw [integral_finset_sum _ (fun p _ => (hint _ _).const_mul _)]
  apply Finset.sum_congr rfl; intro p _
  rw [integral_const_mul]

end Lemma2

section Lemma2Final

variable {n k : ℕ}

lemma kron_one_eq_RU (hkn : k ≤ n) (φ : α → ℂ) :
    kronSites hkn (1 : Matrix (Fin k → α) (Fin k → α) ℂ) (tpow (n - k) (proj φ)) =
      RU ((Finset.univ : Finset (Fin k)).map (embF hkn)) φ := by
  ext i i'
  rw [kronSites_apply]
  simp only [RU, Matrix.of_apply]
  rw [prod_split hkn]
  simp only [mem_map_embF_inl, Finset.mem_univ, if_true, if_neg (not_mem_map_embF_inr hkn _ _), tpow,
    Matrix.of_apply, proj, vecMulVec_apply, Pi.star_apply, siteSplit_fst', siteSplit_snd', one_apply]
  congr 1
  rw [Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h t _; exact congrFun h t
  · intro h; funext t; exact h t (Finset.mem_univ t)

end Lemma2Final

theorem lemma2_main [Nonempty α] (n k j : ℕ) (hjk : j ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    ((symDim (Fintype.card α) (n - k) : ℂ) •
          matInt μφ (fun φ => defectProj k j φ * postsel hkn (proj Ψ) φ) =
        ((pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)) ∧
      ((symDim (Fintype.card α) (n - k) : ℂ) •
          matInt μφ (fun φ => postsel hkn (proj Ψ) φ * defectProj k j φ) =
        ((pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)) ∧
      ((symDim (Fintype.card α) (n - k) : ℂ) • matInt μφ (fun φ => postsel hkn (proj Ψ) φ) =
        ptraceLast hkn (proj Ψ)) := by
  set D := Fintype.card α with hD
  have hD1 : 1 ≤ D := Fintype.card_pos
  have hint : ∀ q p, Integrable (fun φ => kronSites hkn (defectProj k j φ) (tpow (n - k) (proj φ)) q p) μφ := by
    intro q p
    simp_rw [integrand_decomp j hkn, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact integrable_finset_sum _ (fun S _ => integrable_finset_sum _ (fun T _ =>
      (RU_integrable μφ hμ _ q p).const_mul _))
  have hint1 : ∀ q p, Integrable (fun φ => kronSites hkn ((fun _ : α → ℂ => (1 : Matrix (Fin k → α) (Fin k → α) ℂ)) φ)
      (tpow (n - k) (proj φ)) q p) μφ := by
    intro q p
    simp_rw [kron_one_eq_RU hkn]
    exact RU_integrable μφ hμ _ q p
  obtain ⟨hM1, hM2⟩ := L1Aux.lemma1_main j hjk hkn μφ hμ
  set c : ℂ := (((1 / (symDim D n : ℝ)) * ((Nat.choose k j : ℝ) / Nat.choose n j) *
        (Nat.choose (D + j - 2) j : ℝ) : ℝ) : ℂ) with hc
  have hsd : (symDim D (n - k) : ℂ) = ((Fintype.card (Sym α (n - k)) : ℕ) : ℂ) := by
    rw [Sym.card_sym_eq_choose, ← hD]
    unfold symDim
    rw [Nat.choose_symm_of_eq_add (by omega : n - k + D - 1 = (D - 1) + (n - k)),
      show D + (n - k) - 1 = n - k + D - 1 by omega]
  have hpc : (symDim D (n - k) : ℂ) * c = ((pCoef D n k j : ℝ) : ℂ) := by
    rw [hc]; unfold pCoef; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [trace_left μφ hkn (fun φ => defectProj k j φ) (proj Ψ) hint]
    rw [← symProj_proj Ψ hsym, ← Matrix.mul_assoc, hM1, Matrix.smul_mul, symProj_proj Ψ hsym,
      ptraceLast_smul, smul_smul, hpc]
  · rw [trace_right μφ hkn (fun φ => defectProj k j φ) (proj Ψ) hint]
    rw [← proj_symProj Ψ hsym, Matrix.mul_assoc, hM2, Matrix.mul_smul, proj_symProj Ψ hsym,
      ptraceLast_smul, smul_smul, hpc]
  · have h1 : (fun φ => postsel hkn (proj Ψ) φ) =
        fun φ => (fun _ : α → ℂ => (1 : Matrix (Fin k → α) (Fin k → α) ℂ)) φ * postsel hkn (proj Ψ) φ := by
      funext φ; simp
    rw [h1, trace_left μφ hkn _ (proj Ψ) hint1]
    simp_rw [kron_one_eq_RU hkn]
    have hR := (RU_symProj μφ hμ ((Finset.univ : Finset (Fin k)).map (embF hkn))).1
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hR
    rw [← symProj_proj Ψ hsym, ← Matrix.mul_assoc, hR, Matrix.smul_mul, symProj_proj Ψ hsym,
      ptraceLast_smul, smul_smul, hsd]
    rw [mul_inv_cancel₀, one_smul]
    have : 0 < Fintype.card (Sym α (n - k)) := by
      rw [Sym.card_sym_eq_choose]; apply Nat.choose_pos; omega
    exact_mod_cast this.ne'

end L2Aux

theorem solution {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n k j : ℕ) (hjk : j ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    ((symDim (Fintype.card α) (n - k) : ℂ) •
          matInt μφ (fun φ => defectProj k j φ * postsel hkn (proj Ψ) φ) =
        ((pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)) ∧
      ((symDim (Fintype.card α) (n - k) : ℂ) •
          matInt μφ (fun φ => postsel hkn (proj Ψ) φ * defectProj k j φ) =
        ((pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)) ∧
      ((symDim (Fintype.card α) (n - k) : ℂ) • matInt μφ (fun φ => postsel hkn (proj Ψ) φ) =
        ptraceLast hkn (proj Ψ)) := L2Aux.lemma2_main n k j hjk hkn Ψ hsym μφ hμ
