-- Prove2me | solution 1 for DeFinettiAnyDist.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:08:18.193962+00:00
-- url     : https://prove2.me/submissions/b65b9b8f-2d05-4d2d-bb32-085ed5075610

import Mathlib
import Definitions.hex_ef.hex_3e.Def_DeFinettiAnyDist_Basic
import Definitions.hex_1d.hex_4b.Def_DeFinettiAnyDist_AlmostIID
import Definitions.hex_7c.hex_96.Def_DeFinettiAnyDist_PureSetting
import Definitions.hex_b3.hex_80.Def_DeFinettiAnyDist_Divergences

set_option autoImplicit false
set_option linter.all false

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder ENNReal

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


namespace C1Aux

open L1Aux L2Aux

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The postselected operator is a projector onto a vector. -/
lemma postsel_proj {n k : ℕ} (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (φ : α → ℂ) :
    postsel hkn (proj Ψ) φ = proj (fun i : Fin k → α => ∑ x, star (vtpow (n - k) φ x) *
      Ψ ((siteSplit α k n hkn).symm (i, x))) := by
  ext i j
  simp only [postsel, Matrix.of_apply, proj, vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star]
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  ring

lemma proj_psd {ι : Type*} [Fintype ι] (w : ι → ℂ) : (proj w).PosSemidef := by
  unfold proj
  exact Matrix.posSemidef_vecMulVec_self_star w

lemma integral_comb (μ : Measure (α → ℂ)) (g : (α → ℂ) → ℂ) (c d : ℂ) :
    c * ((∫ a, g a ∂μ) * d) = ∫ a, c * (g a * d) ∂μ := by
  rw [integral_const_mul, integral_mul_const]

lemma integral_star' (μ : Measure (α → ℂ)) (g : (α → ℂ) → ℂ) :
    star (∫ a, g a ∂μ) = ∫ a, star (g a) ∂μ := (integral_conj).symm

/-- Integral of PSD-valued functions is PSD. -/
lemma matInt_psd {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (α → ℂ)) (A : (α → ℂ) → Matrix ι ι ℂ)
    (hA : ∀ φ, (A φ).PosSemidef) (hint : ∀ i j, Integrable (fun φ => A φ i j) μ) :
    (matInt μ A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    show star (∫ x, A x j i ∂μ) = ∫ x, A x i j ∂μ
    rw [integral_star' μ (fun x => A x j i)]
    congr 1; funext x
    have := congrFun (congrFun (hA x).1 i) j
    simpa [conjTranspose_apply] using this
  · intro x
    have hq : star x ⬝ᵥ (matInt μ A *ᵥ x) = ∫ φ, star x ⬝ᵥ (A φ *ᵥ x) ∂μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      rw [integral_finset_sum]
      · apply Finset.sum_congr rfl; intro i _
        rw [integral_finset_sum]
        · apply Finset.sum_congr rfl; intro j _
          exact integral_comb μ (fun a => A a i j) _ _
        · intro j _; exact ((hint i j).mul_const _).const_mul _
      · intro i _; exact integrable_finset_sum _ (fun j _ => ((hint i j).mul_const _).const_mul _)
    rw [hq]
    have hnn : ∀ φ, 0 ≤ star x ⬝ᵥ (A φ *ᵥ x) := fun φ =>
      ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA φ)).2 x)
    have hint' : Integrable (fun φ => star x ⬝ᵥ (A φ *ᵥ x)) μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
        ((hint i j).mul_const _).const_mul _))
    rw [Complex.nonneg_iff]
    constructor
    · have h := integral_re hint'
      change ∫ a, (star x ⬝ᵥ (A a *ᵥ x)).re ∂μ = (∫ a, star x ⬝ᵥ (A a *ᵥ x) ∂μ).re at h
      rw [← h]
      exact integral_nonneg (fun φ => (Complex.nonneg_iff.mp (hnn φ)).1)
    · have h := integral_im hint'
      change ∫ a, (star x ⬝ᵥ (A a *ᵥ x)).im ∂μ = (∫ a, star x ⬝ᵥ (A a *ᵥ x) ∂μ).im at h
      rw [← h]
      have : (fun φ => (star x ⬝ᵥ (A φ *ᵥ x)).im) = fun _ => 0 := by
        funext φ; exact ((Complex.nonneg_iff.mp (hnn φ)).2).symm
      rw [this, integral_zero]

section Integrability

lemma bound_on_ball (f : (α → ℂ) → ℂ) (hf : Continuous f) :
    ∃ C, ∀ v : α → ℂ, IsUnitVec v → ‖f v‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : α → ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C, fun v hv => hC v ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  exact norm_le_one_of_unit v hv a

lemma integrable_of_cont (μ : Measure (α → ℂ)) [IsFiniteMeasure μ] (hu : ∀ᵐ v ∂μ, IsUnitVec v)
    (f : (α → ℂ) → ℂ) (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := bound_on_ball f hf
  apply Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
  filter_upwards [hu] with v hv
  exact hC v hv

lemma cont_tpow_proj (k : ℕ) : Continuous (fun φ : α → ℂ => tpow k (proj φ)) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  simp only [tpow, Matrix.of_apply, proj, vecMulVec_apply, Pi.star_apply]
  apply continuous_finset_prod; intro t _
  exact (continuous_apply _).mul (continuous_apply _).star

lemma cont_postsel {n k : ℕ} (hkn : k ≤ n) (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) :
    Continuous (fun φ : α → ℂ => postsel hkn Ψ φ) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  simp only [postsel, Matrix.of_apply, vtpow]
  apply continuous_finset_sum; intro x _
  apply continuous_finset_sum; intro y _
  apply Continuous.mul
  · apply Continuous.mul
    · exact (continuous_finset_prod _ (fun t _ => continuous_apply (x t))).star
    · exact continuous_const
  · exact continuous_finset_prod _ (fun t _ => continuous_apply (y t))

lemma cont_entry {ι : Type*} {F : (α → ℂ) → Matrix ι ι ℂ} (hF : Continuous F) (i j : ι) :
    Continuous (fun φ => F φ i j) := hF.matrix_elem i j

end Integrability

section Pointwise

variable {n k : ℕ}

lemma defectProj_zero (φ : α → ℂ) : defectProj k 0 φ = tpow k (proj φ) := by
  unfold defectProj
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  ext i j
  simp [tpow]

lemma tpow_proj_eq (φ : α → ℂ) : tpow k (proj φ) = proj (vtpow k φ) := by
  ext i j
  simp only [tpow, Matrix.of_apply, proj, vecMulVec_apply, vtpow, Pi.star_apply, star_prod,
    Finset.prod_mul_distrib]

lemma proj_sandwich' {ι : Type*} [Fintype ι] (Z : Matrix ι ι ℂ) (v : ι → ℂ) :
    proj v * Z * proj v = (star v ⬝ᵥ (Z *ᵥ v)) • proj v := by
  unfold proj
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec]
  ext i j
  simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma vtpow_split (hkn : k ≤ n) (φ : α → ℂ) (i : Fin k → α) (x : Fin (n - k) → α) :
    vtpow n φ ((siteSplit α k n hkn).symm (i, x)) = vtpow k φ i * vtpow (n - k) φ x := by
  simp only [vtpow]
  rw [prod_split hkn]
  congr 1
  · apply Finset.prod_congr rfl; intro s _
    have := congrFun (congrArg Prod.fst ((siteSplit α k n hkn).apply_symm_apply (i, x))) s
    rw [siteSplit_fst'] at this
    exact congrArg φ this
  · apply Finset.prod_congr rfl; intro s _
    have := congrFun (congrArg Prod.snd ((siteSplit α k n hkn).apply_symm_apply (i, x))) s
    rw [siteSplit_snd'] at this
    exact congrArg φ this

lemma dot_postsel (hkn : k ≤ n) (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) (φ : α → ℂ) :
    star (vtpow k φ) ⬝ᵥ (postsel hkn Ψ φ *ᵥ vtpow k φ) = star (vtpow n φ) ⬝ᵥ (Ψ *ᵥ vtpow n φ) := by
  have hL : star (vtpow k φ) ⬝ᵥ (postsel hkn Ψ φ *ᵥ vtpow k φ) =
      ∑ i : Fin k → α, ∑ j : Fin k → α, ∑ x : Fin (n - k) → α, ∑ y : Fin (n - k) → α,
        star (vtpow k φ i) * (star (vtpow (n - k) φ x) * Ψ ((siteSplit α k n hkn).symm (i, x))
          ((siteSplit α k n hkn).symm (j, y)) * vtpow (n - k) φ y) * vtpow k φ j := by
    simp only [dotProduct, mulVec, postsel, Matrix.of_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl
      (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))))
  have hR : star (vtpow n φ) ⬝ᵥ (Ψ *ᵥ vtpow n φ) =
      ∑ i : Fin k → α, ∑ x : Fin (n - k) → α, ∑ j : Fin k → α, ∑ y : Fin (n - k) → α,
        star (vtpow k φ i * vtpow (n - k) φ x) * (Ψ ((siteSplit α k n hkn).symm (i, x))
          ((siteSplit α k n hkn).symm (j, y)) * (vtpow k φ j * vtpow (n - k) φ y)) := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [sum_split hkn]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro x _
    rw [sum_split hkn, Finset.mul_sum, vtpow_split hkn]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _
    rw [vtpow_split hkn]
  rw [hL, hR]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro y _
  rw [star_mul']
  ring

lemma PXP (hkn : k ≤ n) (Ψ : Matrix (Fin n → α) (Fin n → α) ℂ) (φ : α → ℂ) :
    tpow k (proj φ) * postsel hkn Ψ φ * tpow k (proj φ) =
      (star (vtpow n φ) ⬝ᵥ (Ψ *ᵥ vtpow n φ)) • tpow k (proj φ) := by
  rw [tpow_proj_eq, proj_sandwich', dot_postsel]

end Pointwise

section MatIntLin

variable {ι : Type*} [Fintype ι] (μ : Measure (α → ℂ))

lemma matInt_add (A B : (α → ℂ) → Matrix ι ι ℂ) (hA : ∀ i j, Integrable (fun φ => A φ i j) μ)
    (hB : ∀ i j, Integrable (fun φ => B φ i j) μ) :
    matInt μ (fun φ => A φ + B φ) = matInt μ A + matInt μ B := by
  ext i j
  show ∫ φ, (A φ + B φ) i j ∂μ = (∫ φ, A φ i j ∂μ) + ∫ φ, B φ i j ∂μ
  simp only [Matrix.add_apply]
  exact integral_add (hA i j) (hB i j)

lemma matInt_sub (A B : (α → ℂ) → Matrix ι ι ℂ) (hA : ∀ i j, Integrable (fun φ => A φ i j) μ)
    (hB : ∀ i j, Integrable (fun φ => B φ i j) μ) :
    matInt μ (fun φ => A φ - B φ) = matInt μ A - matInt μ B := by
  ext i j
  show ∫ φ, (A φ - B φ) i j ∂μ = (∫ φ, A φ i j ∂μ) - ∫ φ, B φ i j ∂μ
  simp only [Matrix.sub_apply]
  exact integral_sub (hA i j) (hB i j)

lemma matInt_smul (c : ℂ) (A : (α → ℂ) → Matrix ι ι ℂ) :
    matInt μ (fun φ => c • A φ) = c • matInt μ A := by
  ext i j
  show ∫ φ, (c • A φ) i j ∂μ = c * ∫ φ, A φ i j ∂μ
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

lemma matInt_fsmul (f : (α → ℂ) → ℂ) (A : (α → ℂ) → Matrix ι ι ℂ) (c : ℂ) (hf : ∀ φ, f φ = c) :
    matInt μ (fun φ => f φ • A φ) = c • matInt μ A := by
  simp_rw [hf]; exact matInt_smul μ c A

end MatIntLin

section Dens

variable {n : ℕ}

lemma dens_eq (Ψ : (Fin n → α) → ℂ) (v : (Fin n → α) → ℂ) :
    star v ⬝ᵥ (proj Ψ *ᵥ v) = ((Complex.normSq (star Ψ ⬝ᵥ v) : ℝ) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  have h1 : (starRingEnd ℂ) (star Ψ ⬝ᵥ v) = star v ⬝ᵥ Ψ := by
    simp only [dotProduct, map_sum, map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [h1]
  simp only [proj, dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro q _
  ring

lemma corDensity_nonneg (Ψ : (Fin n → α) → ℂ) (φ : α → ℂ) : 0 ≤ corDensity n (proj Ψ) φ := by
  unfold corDensity
  rw [dens_eq, Complex.ofReal_re]
  exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

lemma corDensity_C (Ψ : (Fin n → α) → ℂ) (φ : α → ℂ) :
    ((corDensity n (proj Ψ) φ : ℝ) : ℂ) =
      (symDim (Fintype.card α) n : ℂ) * (star (vtpow n φ) ⬝ᵥ (proj Ψ *ᵥ vtpow n φ)) := by
  unfold corDensity
  rw [dens_eq, Complex.ofReal_re]
  push_cast; ring

lemma cont_corDensity (Ψ : (Fin n → α) → ℂ) : Continuous (fun φ => corDensity n (proj Ψ) φ) := by
  unfold corDensity
  apply Continuous.mul continuous_const
  apply Complex.continuous_re.comp
  simp only [dotProduct, mulVec, Pi.star_apply, vtpow]
  apply continuous_finset_sum; intro p _
  apply Continuous.mul
  · exact (continuous_finset_prod _ (fun t _ => continuous_apply (p t))).star
  · apply continuous_finset_sum; intro q _
    exact continuous_const.mul (continuous_finset_prod _ (fun t _ => continuous_apply (q t)))

end Dens

section CorMeasure

variable {n : ℕ}

lemma matInt_corMeasure {ι : Type*} [Fintype ι] (μ : Measure (α → ℂ)) (Ψ : (Fin n → α) → ℂ)
    (F : (α → ℂ) → Matrix ι ι ℂ) :
    matInt (corMeasure μ n (proj Ψ)) F = matInt μ (fun φ => ((corDensity n (proj Ψ) φ : ℝ) : ℂ) • F φ) := by
  ext i j
  show ∫ φ, F φ i j ∂(corMeasure μ n (proj Ψ)) = ∫ φ, (((corDensity n (proj Ψ) φ : ℝ) : ℂ) • F φ) i j ∂μ
  unfold corMeasure
  have hmeas : Measurable (fun v => Real.toNNReal (corDensity n (proj Ψ) v)) :=
    (cont_corDensity Ψ).measurable.real_toNNReal
  have := integral_withDensity_eq_integral_smul hmeas (fun φ => F φ i j) (μ := μ)
  have e : (fun v => ENNReal.ofReal (corDensity n (proj Ψ) v)) =
      (fun v => ((Real.toNNReal (corDensity n (proj Ψ) v) : NNReal) : ENNReal)) := rfl
  rw [e, this]
  apply integral_congr_ae
  filter_upwards with φ
  simp only [Matrix.smul_apply, smul_eq_mul, NNReal.smul_def, Real.coe_toNNReal _ (corDensity_nonneg Ψ φ)]
  rw [Complex.real_smul]

lemma RU_empty (φ : α → ℂ) : RU (∅ : Finset (Fin n)) φ = proj (vtpow n φ) := by
  ext i j
  simp [RU, proj, vecMulVec_apply, vtpow, star_prod, Finset.prod_mul_distrib]

lemma trace_proj_mul {ι : Type*} [Fintype ι] (v : ι → ℂ) (M : Matrix ι ι ℂ) :
    (proj v * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [trace, diag, mul_apply, proj, vecMulVec_apply, dotProduct, mulVec, Pi.star_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

lemma integral_dens [Nonempty α] (μ : Measure (α → ℂ)) (hμ : IsUniformPure μ) (Ψ : (Fin n → α) → ℂ)
    (hΨ : IsUnitVec Ψ) (hsym : IsSymVec Ψ) :
    ∫ φ, corDensity n (proj Ψ) φ ∂μ = 1 := by
  haveI := hμ.1
  have hC : ∀ φ, ((corDensity n (proj Ψ) φ : ℝ) : ℂ) =
      (symDim (Fintype.card α) n : ℂ) * (RU (∅ : Finset (Fin n)) φ * proj Ψ).trace := by
    intro φ
    rw [corDensity_C, RU_empty, trace_proj_mul]
  have hint : ∀ p q : Fin n → α, Integrable (fun φ => RU (∅ : Finset (Fin n)) φ p q) μ :=
    fun p q => RU_integrable μ hμ _ p q
  have h1 : ∫ φ, (RU (∅ : Finset (Fin n)) φ * proj Ψ).trace ∂μ =
      (matInt μ (RU (∅ : Finset (Fin n))) * proj Ψ).trace := by
    simp only [trace, diag, mul_apply]
    rw [integral_finset_sum _ (fun p _ => integrable_finset_sum _ (fun q _ => (hint p q).mul_const _))]
    apply Finset.sum_congr rfl; intro p _
    rw [integral_finset_sum _ (fun q _ => (hint p q).mul_const _)]
    apply Finset.sum_congr rfl; intro q _
    rw [integral_mul_const]; rfl
  have h2 : (matInt μ (RU (∅ : Finset (Fin n))) * proj Ψ).trace =
      ((Fintype.card (Sym α n) : ℕ) : ℂ)⁻¹ := by
    have hR := (RU_symProj μ hμ (∅ : Finset (Fin n))).1
    rw [Finset.card_empty, Nat.sub_zero] at hR
    rw [← symProj_proj Ψ hsym, ← Matrix.mul_assoc, hR, Matrix.smul_mul, trace_smul, symProj_proj Ψ hsym]
    have htr : (proj Ψ).trace = 1 := by
      rw [show proj Ψ = proj Ψ * 1 by rw [Matrix.mul_one], trace_proj_mul, Matrix.one_mulVec]
      unfold IsUnitVec at hΨ
      simp only [dotProduct, Pi.star_apply]
      have : ∀ p, star (Ψ p) * Ψ p = ((‖Ψ p‖ ^ 2 : ℝ) : ℂ) := by
        intro p; rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [this]
      rw [← Complex.ofReal_sum, hΨ, Complex.ofReal_one]
    rw [htr, smul_eq_mul, mul_one]
  have hsd : (symDim (Fintype.card α) n : ℂ) = ((Fintype.card (Sym α n) : ℕ) : ℂ) := by
    rw [Sym.card_sym_eq_choose]
    unfold symDim
    have hD : 1 ≤ Fintype.card α := Fintype.card_pos
    rw [Nat.choose_symm_of_eq_add (by omega : n + Fintype.card α - 1 = (Fintype.card α - 1) + n),
      show Fintype.card α + n - 1 = n + Fintype.card α - 1 by omega]
  have hne : ((Fintype.card (Sym α n) : ℕ) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (Sym α n) := by
      rw [Sym.card_sym_eq_choose]; apply Nat.choose_pos
      have := Fintype.card_pos (α := α); omega
    exact_mod_cast this.ne'
  have key : ((∫ φ, corDensity n (proj Ψ) φ ∂μ : ℝ) : ℂ) = 1 := by
    rw [← integral_complex_ofReal]
    simp_rw [hC]
    rw [integral_const_mul, h1, h2, hsd, mul_inv_cancel₀ hne]
  exact_mod_cast key

end CorMeasure

section Ineq

lemma choose_rec (m E : ℕ) : (Nat.choose (m + (E + 1)) (E + 1) : ℝ) * (E + 1) = (m + E + 1) * Nat.choose (m + E) E := by
  have h1 := Nat.choose_succ_right_eq (m + E + 1) E
  have h2 := Nat.choose_mul_succ_eq (m + E) E
  have h3 : (m + E + 1).choose (E + 1) * (E + 1) = (m + E).choose E * (m + E + 1) := h1.trans h2.symm
  rw [show m + (E + 1) = m + E + 1 by ring]
  have h4 : (((m + E + 1).choose (E + 1) * (E + 1) : ℕ) : ℝ) = (((m + E).choose E * (m + E + 1) : ℕ) : ℝ) := by
    rw [h3]
  push_cast at h4
  linarith

lemma choose_ratio (n k E : ℕ) (hkn : k ≤ n) :
    (Nat.choose (n + E) E : ℝ) * ((n - k : ℕ) : ℝ) ^ E ≤ (Nat.choose (n - k + E) E : ℝ) * (n : ℝ) ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    have hA := choose_rec n E
    have hB := choose_rec (n - k) E
    have hM : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
    have hM0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hE : (0 : ℝ) < E + 1 := by positivity
    have key : ((n : ℝ) + E + 1) * ((n - k : ℕ) : ℝ) ≤ (((n - k : ℕ) : ℝ) + E + 1) * n := by nlinarith
    have hpos1 : (0 : ℝ) ≤ (Nat.choose (n + E) E : ℝ) * ((n - k : ℕ) : ℝ) ^ E := by positivity
    have hpos2 : (0 : ℝ) ≤ ((n : ℝ) + E + 1) * ((n - k : ℕ) : ℝ) := by positivity
    have h1 : (Nat.choose (n + (E + 1)) (E + 1) : ℝ) * ((n - k : ℕ) : ℝ) ^ (E + 1) * (E + 1) =
        ((n : ℝ) + E + 1) * ((n - k : ℕ) : ℝ) * ((Nat.choose (n + E) E : ℝ) * ((n - k : ℕ) : ℝ) ^ E) := by
      rw [pow_succ]
      calc (Nat.choose (n + (E + 1)) (E + 1) : ℝ) * (((n - k : ℕ) : ℝ) ^ E * ((n - k : ℕ) : ℝ)) * (E + 1)
          = ((Nat.choose (n + (E + 1)) (E + 1) : ℝ) * (E + 1)) * (((n - k : ℕ) : ℝ) ^ E * ((n - k : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hA]; ring
    have h2 : (Nat.choose (n - k + (E + 1)) (E + 1) : ℝ) * (n : ℝ) ^ (E + 1) * (E + 1) =
        (((n - k : ℕ) : ℝ) + E + 1) * n * ((Nat.choose (n - k + E) E : ℝ) * (n : ℝ) ^ E) := by
      rw [pow_succ]
      calc (Nat.choose (n - k + (E + 1)) (E + 1) : ℝ) * ((n : ℝ) ^ E * (n : ℝ)) * (E + 1)
          = ((Nat.choose (n - k + (E + 1)) (E + 1) : ℝ) * (E + 1)) * ((n : ℝ) ^ E * (n : ℝ)) := by ring
        _ = _ := by rw [hB]; ring
    have h3 : (Nat.choose (n + (E + 1)) (E + 1) : ℝ) * ((n - k : ℕ) : ℝ) ^ (E + 1) * (E + 1) ≤
        (Nat.choose (n - k + (E + 1)) (E + 1) : ℝ) * (n : ℝ) ^ (E + 1) * (E + 1) := by
      rw [h1, h2]
      exact mul_le_mul key ih hpos1 (by positivity)
    exact le_of_mul_le_mul_right h3 hE

lemma p0_bound (D n k : ℕ) (hD : 1 ≤ D) (hkn : k ≤ n) :
    1 - (D : ℝ) * k / n ≤ pCoef D n k 0 := by
  unfold pCoef symDim
  simp only [Nat.choose_zero_right, Nat.cast_one, div_one, mul_one]
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 1 := ⟨D - 1, by omega⟩
  rw [show E + 1 - 1 = E by omega, show n - k + (E + 1) - 1 = n - k + E by omega,
    show n + (E + 1) - 1 = n + E by omega]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hk : k = 0 := by omega
    subst hk
    simp
  · have hA : (0 : ℝ) < Nat.choose (n + E) E := by exact_mod_cast Nat.choose_pos (by omega)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hr := choose_ratio n k E hkn
    have hratio : (((n - k : ℕ) : ℝ) / n) ^ E ≤ (Nat.choose (n - k + E) E : ℝ) / Nat.choose (n + E) E := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hA]
      linarith
    have hbern : 1 + (E : ℝ) * (-(k : ℝ) / n) ≤ (1 + (-(k : ℝ) / n)) ^ E := by
      apply one_add_mul_le_pow
      have : (k : ℝ) / n ≤ 1 := by rw [div_le_one hn']; exact_mod_cast hkn
      have : -(k : ℝ) / n = -((k : ℝ) / n) := by ring
      linarith
    have he : (1 + (-(k : ℝ) / n)) = ((n - k : ℕ) : ℝ) / n := by
      rw [Nat.cast_sub hkn]; field_simp; ring
    rw [he] at hbern
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
    calc 1 - ((E + 1 : ℕ) : ℝ) * k / n ≤ 1 + (E : ℝ) * (-(k : ℝ) / n) := by
          push_cast
          have : ((E : ℝ) + 1) * k / n = (E : ℝ) * (k / n) + k / n := by ring
          have h2 : (E : ℝ) * (-(k : ℝ) / n) = -((E : ℝ) * (k / n)) := by ring
          rw [this, h2]; linarith
      _ ≤ _ := hbern.trans hratio

end Ineq

section Final

variable {n k : ℕ}

lemma integrable_of_cont_real (μ : Measure (α → ℂ)) [IsFiniteMeasure μ] (hu : ∀ᵐ v ∂μ, IsUnitVec v)
    (f : (α → ℂ) → ℝ) (hf : Continuous f) : Integrable f μ := by
  have := integrable_of_cont μ hu (fun v => (f v : ℂ)) (Complex.continuous_ofReal.comp hf)
  have h2 := this.re
  simpa using h2

lemma ptraceLast_proj_psd (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) : (ptraceLast hkn (proj Ψ)).PosSemidef := by
  have : ptraceLast hkn (proj Ψ) = ∑ x : Fin (n - k) → α,
      proj (fun i : Fin k → α => Ψ ((siteSplit α k n hkn).symm (i, x))) := by
    ext i j
    rw [ptraceLast_apply, Matrix.sum_apply]
    simp [proj, vecMulVec_apply]
  rw [this]
  exact Matrix.posSemidef_sum _ (fun x _ => proj_psd _)

theorem cor1_main [Nonempty α] (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ) (hsym : IsSymVec Ψ)
    (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    IsPureStateMeasure (corMeasure μφ n (proj Ψ)) ∧
      MatIntegrable (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) ∧
      (matInt (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) -
        ((1 - (Fintype.card α : ℝ) * k / n : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef := by
  haveI := hμ.1
  set D := Fintype.card α with hD
  have hD1 : 1 ≤ D := Fintype.card_pos
  have hdensint : Integrable (fun φ => corDensity n (proj Ψ) φ) μφ :=
    integrable_of_cont_real μφ hμ.2.1 _ (cont_corDensity Ψ)
  have hprob : IsProbabilityMeasure (corMeasure μφ n (proj Ψ)) := by
    constructor
    unfold corMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdensint (Filter.Eventually.of_forall (fun φ => corDensity_nonneg Ψ φ)),
      integral_dens μφ hμ Ψ hΨ hsym, ENNReal.ofReal_one]
  have hae : ∀ᵐ v ∂(corMeasure μφ n (proj Ψ)), IsUnitVec v := by
    unfold corMeasure
    exact (withDensity_absolutelyContinuous μφ _).ae_le hμ.2.1
  refine ⟨⟨hprob, hae⟩, ?_, ?_⟩
  · intro i j
    exact integrable_of_cont _ hae _ (cont_entry (cont_tpow_proj k) i j)
  · -- the operator inequality
    set P : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ := fun φ => tpow k (proj φ) with hP
    set X : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ := fun φ => postsel hkn (proj Ψ) φ with hX
    set lam : ℝ := pCoef D n k 0 with hlam
    set Y : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ :=
      fun φ => (P φ - (lam : ℂ) • 1) * X φ * (P φ - (lam : ℂ) • 1) with hY
    have hcontP : Continuous P := cont_tpow_proj k
    have hcontX : Continuous X := cont_postsel hkn (proj Ψ)
    have hiP : ∀ i j, Integrable (fun φ => P φ i j) μφ := fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry hcontP i j)
    have hiX : ∀ i j, Integrable (fun φ => X φ i j) μφ := fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry hcontX i j)
    have hiPX : ∀ i j, Integrable (fun φ => (P φ * X φ) i j) μφ := fun i j =>
      integrable_of_cont μφ hμ.2.1 _ (cont_entry (hcontP.matrix_mul hcontX) i j)
    have hiXP : ∀ i j, Integrable (fun φ => (X φ * P φ) i j) μφ := fun i j =>
      integrable_of_cont μφ hμ.2.1 _ (cont_entry (hcontX.matrix_mul hcontP) i j)
    have hiPXP : ∀ i j, Integrable (fun φ => (P φ * X φ * P φ) i j) μφ := fun i j =>
      integrable_of_cont μφ hμ.2.1 _ (cont_entry ((hcontP.matrix_mul hcontX).matrix_mul hcontP) i j)
    have hcontY : Continuous Y := by
      have hB : Continuous (fun φ => P φ - (lam : ℂ) • (1 : Matrix (Fin k → α) (Fin k → α) ℂ)) :=
        hcontP.sub continuous_const
      exact (hB.matrix_mul hcontX).matrix_mul hB
    have hiY : ∀ i j, Integrable (fun φ => Y φ i j) μφ := fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry hcontY i j)
    -- Y is PSD pointwise
    have hYpsd : ∀ φ, (Y φ).PosSemidef := by
      intro φ
      have hXpsd : (X φ).PosSemidef := by rw [hX]; simp only; rw [postsel_proj]; exact proj_psd _
      have hBh : (P φ - (lam : ℂ) • (1 : Matrix (Fin k → α) (Fin k → α) ℂ))ᴴ = P φ - (lam : ℂ) • 1 := by
        rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
        congr 1
        rw [hP]; simp only; rw [tpow_proj_eq]; unfold proj; rw [conjTranspose_vecMulVec, star_star]
      have := hXpsd.mul_mul_conjTranspose_same (P φ - (lam : ℂ) • 1)
      rw [hBh] at this
      exact this
    have hYint := matInt_psd μφ Y hYpsd hiY
    -- expansion of Y
    have hYexp : ∀ φ, Y φ = P φ * X φ * P φ - (lam : ℂ) • (P φ * X φ) - (lam : ℂ) • (X φ * P φ) +
        ((lam : ℂ) * lam) • X φ := by
      intro φ
      simp only [hY, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
      abel
    -- Lemma 2 facts
    obtain ⟨L1, L2, L3⟩ := L2Aux.lemma2_main n k 0 (Nat.zero_le _) hkn Ψ hsym μφ hμ
    simp_rw [defectProj_zero] at L1 L2
    have hsdpos : (0 : ℝ) < symDim D (n - k) := by
      unfold symDim; exact_mod_cast Nat.choose_pos (by omega)
    have hsdnpos : (0 : ℝ) < symDim D n := by
      unfold symDim; exact_mod_cast Nat.choose_pos (by omega)
    have hlamv : lam = (symDim D (n - k) : ℝ) / symDim D n := by
      rw [hlam]; unfold pCoef; simp
    -- the corMeasure integral
    have hcor : matInt (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) =
        (symDim D n : ℂ) • matInt μφ (fun φ => P φ * X φ * P φ) := by
      rw [matInt_corMeasure]
      have : ∀ φ, ((corDensity n (proj Ψ) φ : ℝ) : ℂ) • tpow k (proj φ) =
          (symDim D n : ℂ) • (P φ * X φ * P φ) := by
        intro φ
        rw [corDensity_C, hP, hX]; simp only
        rw [PXP, smul_smul]
      simp_rw [this]
      exact matInt_smul μφ _ _
    -- integrate the expansion
    have hYm : matInt μφ Y = matInt μφ (fun φ => P φ * X φ * P φ) - (lam : ℂ) • matInt μφ (fun φ => P φ * X φ) -
        (lam : ℂ) • matInt μφ (fun φ => X φ * P φ) + ((lam : ℂ) * lam) • matInt μφ X := by
      have e1 : matInt μφ Y = matInt μφ (fun φ => P φ * X φ * P φ - (lam : ℂ) • (P φ * X φ) -
          (lam : ℂ) • (X φ * P φ) + ((lam : ℂ) * lam) • X φ) := by
        congr 1; funext φ; exact hYexp φ
      rw [e1, matInt_add, matInt_sub, matInt_sub, matInt_smul, matInt_smul, matInt_smul]
      · exact hiPXP
      · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact (hiPX i j).const_mul _
      · intro i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact (hiPXP i j).sub ((hiPX i j).const_mul _)
      · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact (hiXP i j).const_mul _
      · intro i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        exact ((hiPXP i j).sub ((hiPX i j).const_mul _)).sub ((hiXP i j).const_mul _)
      · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact (hiX i j).const_mul _
    -- final identity
    have hfinal : matInt (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) -
        ((1 - (D : ℝ) * k / n : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) =
        (symDim D n : ℂ) • matInt μφ Y + ((lam - (1 - (D : ℝ) * k / n) : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) := by
      rw [hcor, hYm]
      have hsdC : (symDim D (n - k) : ℂ) ≠ 0 := by exact_mod_cast hsdpos.ne'
      have hPX : matInt μφ (fun φ => P φ * X φ) = ((symDim D (n - k) : ℂ))⁻¹ • ((lam : ℂ) • ptraceLast hkn (proj Ψ)) := by
        rw [← L1, smul_smul, inv_mul_cancel₀ hsdC, one_smul]
      have hXP : matInt μφ (fun φ => X φ * P φ) = ((symDim D (n - k) : ℂ))⁻¹ • ((lam : ℂ) • ptraceLast hkn (proj Ψ)) := by
        rw [← L2, smul_smul, inv_mul_cancel₀ hsdC, one_smul]
      have hXX : matInt μφ X = ((symDim D (n - k) : ℂ))⁻¹ • ptraceLast hkn (proj Ψ) := by
        rw [← L3, smul_smul, inv_mul_cancel₀ hsdC, one_smul]
      rw [hPX, hXP, hXX]
      have hrel : (symDim D n : ℂ) * (lam : ℂ) = (symDim D (n - k) : ℂ) := by
        have hsdnC' : (symDim D n : ℂ) ≠ 0 := by exact_mod_cast hsdnpos.ne'
        rw [hlamv]; push_cast; field_simp
      simp only [smul_sub, smul_add, smul_smul]
      have hsdnC : (symDim D n : ℂ) ≠ 0 := by exact_mod_cast hsdnpos.ne'
      have c1 : (symDim D n : ℂ) * ((lam : ℂ) * ((symDim D (n - k) : ℂ)⁻¹ * (lam : ℂ))) = (lam : ℂ) := by
        rw [show (symDim D n : ℂ) * ((lam : ℂ) * ((symDim D (n - k) : ℂ)⁻¹ * (lam : ℂ))) =
          ((symDim D n : ℂ) * (lam : ℂ)) * (symDim D (n - k) : ℂ)⁻¹ * (lam : ℂ) by ring, hrel,
          mul_inv_cancel₀ hsdC, one_mul]
      have c2 : (symDim D n : ℂ) * ((lam : ℂ) * (lam : ℂ) * (symDim D (n - k) : ℂ)⁻¹) = (lam : ℂ) := by
        rw [show (symDim D n : ℂ) * ((lam : ℂ) * (lam : ℂ) * (symDim D (n - k) : ℂ)⁻¹) =
          ((symDim D n : ℂ) * (lam : ℂ)) * (symDim D (n - k) : ℂ)⁻¹ * (lam : ℂ) by ring, hrel,
          mul_inv_cancel₀ hsdC, one_mul]
      rw [c1, c2]
      push_cast
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hfinal]
    apply Matrix.PosSemidef.add
    · exact hYint.smul (by exact_mod_cast (Nat.cast_nonneg _ : (0 : ℝ) ≤ symDim D n))
    · apply (ptraceLast_proj_psd hkn Ψ).smul
      have := p0_bound D n k hD1 hkn
      rw [← hlam] at this
      exact_mod_cast (sub_nonneg.mpr this)

end Final

end C1Aux


namespace P2Aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product operator `⊗_t M_t`. -/
def prodOp {k : ℕ} (M : Fin k → Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun i j => ∏ t, M t (i t) (j t)

/-- Product vector `⊗_t u_t`. -/
def prodVec {k : ℕ} (u : Fin k → ι → ℂ) : (Fin k → ι) → ℂ := fun i => ∏ t, u t (i t)

lemma prodOp_apply {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (i j : Fin k → ι) :
    prodOp M i j = ∏ t, M t (i t) (j t) := rfl

lemma prodOp_mul {k : ℕ} (M N : Fin k → Matrix ι ι ℂ) :
    prodOp M * prodOp N = prodOp (fun t => M t * N t) := by
  ext i j
  simp only [mul_apply, prodOp_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma prodOp_mulVec {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (u : Fin k → ι → ℂ) :
    prodOp M *ᵥ prodVec u = prodVec (fun t => M t *ᵥ u t) := by
  ext i
  simp only [mulVec, dotProduct, prodOp_apply, prodVec]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.prod_mul_distrib]

lemma prodOp_conjTranspose {k : ℕ} (M : Fin k → Matrix ι ι ℂ) :
    (prodOp M)ᴴ = prodOp (fun t => (M t)ᴴ) := by
  ext i j
  simp only [conjTranspose_apply, prodOp_apply, star_prod]

lemma trace_prodOp {k : ℕ} (M : Fin k → Matrix ι ι ℂ) :
    (prodOp M).trace = ∏ t, (M t).trace := by
  simp only [trace, diag, prodOp_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma prodOp_one {k : ℕ} : prodOp (fun _ : Fin k => (1 : Matrix ι ι ℂ)) = 1 := by
  ext i j
  simp only [prodOp_apply, one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma prodOp_eq_zero {k : ℕ} (M : Fin k → Matrix ι ι ℂ) (t : Fin k) (ht : M t = 0) :
    prodOp M = 0 := by
  ext i j
  simp only [prodOp_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma tpow_eq_prodOp {k : ℕ} (X : Matrix ι ι ℂ) : tpow k X = prodOp (fun _ => X) := rfl

lemma vtpow_eq_prodVec {k : ℕ} (v : ι → ℂ) : vtpow k v = prodVec (fun _ => v) := rfl

lemma proj_prodVec {k : ℕ} (u : Fin k → ι → ℂ) : proj (prodVec u) = prodOp (fun t => proj (u t)) := by
  ext i j
  simp only [proj, vecMulVec_apply, prodOp_apply, prodVec, Pi.star_apply, star_prod]
  rw [← Finset.prod_mul_distrib]

lemma defectProj_eq {α : Type*} [Fintype α] [DecidableEq α] (k j : ℕ) (φ : α → ℂ) :
    defectProj k j φ = ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
      prodOp (fun t => if t ∈ S then 1 - proj φ else proj φ) := by
  unfold defectProj
  apply Finset.sum_congr rfl
  intro S _
  ext i i'
  simp only [Matrix.of_apply, prodOp_apply]
  apply Finset.prod_congr rfl
  intro t _
  split_ifs <;> rfl

section ProjLemmas

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma star_dot_self (φ : α → ℂ) (hφ : IsUnitVec φ) : star φ ⬝ᵥ φ = 1 := by
  unfold IsUnitVec at hφ
  simp only [dotProduct, Pi.star_apply]
  have : ∀ a, star (φ a) * φ a = ((‖φ a‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp_rw [this]
  rw [← Complex.ofReal_sum, hφ, Complex.ofReal_one]

lemma proj_mul_proj (φ : α → ℂ) (hφ : IsUnitVec φ) : proj φ * proj φ = proj φ := by
  unfold proj
  rw [vecMulVec_mul_vecMulVec, star_dot_self φ hφ, one_smul]

lemma proj_mulVec_self (φ : α → ℂ) (hφ : IsUnitVec φ) : proj φ *ᵥ φ = φ := by
  unfold proj
  rw [vecMulVec_mulVec, star_dot_self φ hφ, MulOpposite.op_one, one_smul]

lemma proj_herm (φ : α → ℂ) : (proj φ)ᴴ = proj φ := by
  unfold proj
  rw [conjTranspose_vecMulVec, star_star]

/-- The product projector for a defect set `S`. -/
def Qp {k : ℕ} (φ : α → ℂ) (S : Finset (Fin k)) : Matrix (Fin k → α) (Fin k → α) ℂ :=
  prodOp (fun t => if t ∈ S then 1 - proj φ else proj φ)

lemma Qp_mul {k : ℕ} (φ : α → ℂ) (hφ : IsUnitVec φ) (S T : Finset (Fin k)) :
    Qp φ S * Qp φ T = if S = T then Qp φ S else 0 := by
  unfold Qp
  rw [prodOp_mul]
  have hpp := proj_mul_proj φ hφ
  split_ifs with h
  · subst h
    congr 1
    funext t
    split_ifs
    · rw [sub_mul, one_mul, mul_sub, mul_one, hpp, sub_self, sub_zero]
    · exact hpp
  · obtain ⟨t, ht⟩ : ∃ t, ¬ (t ∈ S ↔ t ∈ T) := by
      by_contra hc
      push Not at hc
      exact h (Finset.ext hc)
    apply prodOp_eq_zero _ t
    by_cases h1 : t ∈ S
    · have h2 : t ∉ T := fun h2 => ht ⟨fun _ => h2, fun _ => h1⟩
      simp only [if_pos h1, if_neg h2]
      rw [sub_mul, one_mul, hpp, sub_self]
    · have h2 : t ∈ T := by by_contra h2; exact ht ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      simp only [if_neg h1, if_pos h2]
      rw [mul_sub, mul_one, hpp, sub_self]

lemma Qp_herm {k : ℕ} (φ : α → ℂ) (S : Finset (Fin k)) : (Qp φ S)ᴴ = Qp φ S := by
  unfold Qp
  rw [prodOp_conjTranspose]
  congr 1
  funext t
  split_ifs
  · rw [conjTranspose_sub, conjTranspose_one, proj_herm]
  · rw [proj_herm]

lemma almostProj_eq {k : ℕ} (r : ℕ) (φ : α → ℂ) :
    almostProj k r φ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card ≤ r),
      Qp φ S := by
  unfold almostProj
  simp_rw [defectProj_eq]
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr
    · ext S
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_filter, Finset.mem_univ]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro h; exact ⟨S.card, by omega, rfl⟩
    · intro S _; rfl
  · intro j _ j' _ hjj'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_powersetCard] at h1 h2
    omega

lemma almostProj_sq {k : ℕ} (r : ℕ) (φ : α → ℂ) (hφ : IsUnitVec φ) :
    almostProj k r φ * almostProj k r φ = almostProj k r φ := by
  rw [almostProj_eq, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  simp_rw [Qp_mul φ hφ]
  rw [Finset.sum_ite_eq]
  rw [if_pos hS]

lemma almostProj_herm {k : ℕ} (r : ℕ) (φ : α → ℂ) : (almostProj k r φ)ᴴ = almostProj k r φ := by
  rw [almostProj_eq, conjTranspose_sum]
  simp_rw [Qp_herm]

/-- Product vectors that equal `φ` outside a set of at most `r` sites lie in the range of `P`. -/
lemma almostProj_prodVec {k : ℕ} (r : ℕ) (φ : α → ℂ) (hφ : IsUnitVec φ) (u : Fin k → α → ℂ)
    (S₀ : Finset (Fin k)) (hS₀ : S₀.card ≤ r) (hu : ∀ t, t ∉ S₀ → u t = φ) :
    almostProj k r φ *ᵥ prodVec u = prodVec u := by
  rw [almostProj_eq, Matrix.sum_mulVec]
  have hzero : ∀ S : Finset (Fin k), ¬ S ⊆ S₀ → Qp φ S *ᵥ prodVec u = 0 := by
    intro S hS
    obtain ⟨t, htS, htS₀⟩ := Finset.not_subset.mp hS
    unfold Qp
    rw [prodOp_mulVec]
    ext i
    simp only [prodVec, Pi.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    rw [if_pos htS, hu t htS₀, sub_mulVec, one_mulVec, proj_mulVec_self φ hφ, sub_self]
    rfl
  rw [← Finset.sum_subset (s₁ := S₀.powerset)]
  · -- Σ_{S ⊆ S₀} Q_S u = u
    unfold Qp
    simp_rw [prodOp_mulVec]
    ext i
    simp only [Finset.sum_apply, prodVec]
    have key : ∀ t, u t (i t) = (((1 - proj φ) *ᵥ u t) (i t)) + ((proj φ *ᵥ u t) (i t)) := by
      intro t
      rw [sub_mulVec, one_mulVec, Pi.sub_apply]; ring
    have hsplit : ∏ t, u t (i t) = (∏ t ∈ S₀, ((((1 - proj φ) *ᵥ u t) (i t)) + ((proj φ *ᵥ u t) (i t)))) *
        ∏ t ∈ Finset.univ \ S₀, ((proj φ *ᵥ u t) (i t)) := by
      have h1 : ∏ t ∈ S₀, u t (i t) = ∏ t ∈ S₀, ((((1 - proj φ) *ᵥ u t) (i t)) + ((proj φ *ᵥ u t) (i t))) :=
        Finset.prod_congr rfl (fun t _ => key t)
      have h2 : ∏ t ∈ Finset.univ \ S₀, u t (i t) = ∏ t ∈ Finset.univ \ S₀, ((proj φ *ᵥ u t) (i t)) := by
        apply Finset.prod_congr rfl
        intro t ht
        rw [Finset.mem_sdiff] at ht
        rw [hu t ht.2, proj_mulVec_self φ hφ]
      rw [← Finset.prod_sdiff (Finset.subset_univ S₀), h1, h2]
      ring
    have hexp := Finset.prod_add (fun t => ((1 - proj φ) *ᵥ u t) (i t)) (fun t => (proj φ *ᵥ u t) (i t)) S₀
    beta_reduce at hexp
    rw [hsplit, hexp, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [← Finset.prod_sdiff (Finset.subset_univ S₀)]
    rw [mul_comm (∏ t ∈ Finset.univ \ S₀, _), ← Finset.prod_sdiff hS]
    have e1 : ∏ t ∈ S₀ \ S, ((if t ∈ S then 1 - proj φ else proj φ) *ᵥ u t) (i t) =
        ∏ t ∈ S₀ \ S, (proj φ *ᵥ u t) (i t) := by
      apply Finset.prod_congr rfl; intro t ht; rw [Finset.mem_sdiff] at ht; rw [if_neg ht.2]
    have e2 : ∏ t ∈ S, ((if t ∈ S then 1 - proj φ else proj φ) *ᵥ u t) (i t) =
        ∏ t ∈ S, ((1 - proj φ) *ᵥ u t) (i t) := by
      apply Finset.prod_congr rfl; intro t ht; rw [if_pos ht]
    have e3 : ∏ t ∈ Finset.univ \ S₀, ((if t ∈ S then 1 - proj φ else proj φ) *ᵥ u t) (i t) =
        ∏ t ∈ Finset.univ \ S₀, (proj φ *ᵥ u t) (i t) := by
      apply Finset.prod_congr rfl; intro t ht; rw [Finset.mem_sdiff] at ht
      rw [if_neg (fun h => ht.2 (hS h))]
    rw [e1, e2, e3]
    ring
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.card_le_card hS).trans hS₀⟩
  · intro S _ hS
    rw [Finset.mem_powerset] at hS
    exact hzero S hS

end ProjLemmas

section Marg

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}

lemma ptraceSitesR_apply (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) (i j : Fin k → a) :
    ptraceSitesR M i j = ∑ x : Fin k → b, M ((regroup a b k).symm (i, x)) ((regroup a b k).symm (j, x)) := by
  rfl

lemma kronSitesProd_one_apply (X : Matrix (Fin k → a) (Fin k → a) ℂ) (p q : Fin k → a × b) :
    kronSitesProd X (1 : Matrix (Fin k → b) (Fin k → b) ℂ) p q =
      X (fun t => (p t).1) (fun t => (q t).1) * (if (fun t => (p t).2) = (fun t => (q t).2) then 1 else 0) := by
  simp only [kronSitesProd, reindex_apply, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply, one_apply]
  rfl

lemma regroup_symm_apply (i : Fin k → a) (x : Fin k → b) :
    (regroup a b k).symm (i, x) = fun t => (i t, x t) := rfl


end Marg

section Perm

variable {γ : Type*} [Fintype γ] [DecidableEq γ] {k : ℕ}

lemma permMat_conj_apply (π : Equiv.Perm (Fin k)) (M : Matrix (Fin k → γ) (Fin k → γ) ℂ)
    (i j : Fin k → γ) :
    (permMat π * M * (permMat π)ᴴ : Matrix (Fin k → γ) (Fin k → γ) ℂ) i j = M (i ∘ π) (j ∘ π) := by
  simp only [mul_apply, permMat, Matrix.of_apply, conjTranspose_apply]
  have h1 : ∀ l, ∑ m, (if i = m ∘ π.symm then (1 : ℂ) else 0) * M m l = M (i ∘ π) l := by
    intro l
    rw [Finset.sum_eq_single (i ∘ π)]
    · rw [if_pos (by ext t; simp), one_mul]
    · intro m _ hm
      rw [if_neg, zero_mul]
      intro h; apply hm; rw [h]; ext t; simp
    · simp
  simp_rw [h1]
  rw [Finset.sum_eq_single (j ∘ π)]
  · rw [if_pos (by ext t; simp), star_one, mul_one]
  · intro l _ hl
    rw [if_neg, star_zero, mul_zero]
    intro h; apply hl; rw [h]; ext t; simp
  · simp

lemma permMat_conjTranspose_mul (π : Equiv.Perm (Fin k)) :
    (permMat π : Matrix (Fin k → γ) (Fin k → γ) ℂ)ᴴ * permMat π = 1 := by
  ext i j
  simp only [mul_apply, permMat, Matrix.of_apply, conjTranspose_apply, one_apply]
  rw [Finset.sum_eq_single (i ∘ π.symm)]
  · rw [if_pos rfl, star_one, one_mul]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      ext t
      have := congrFun h' (π t)
      simpa using this
  · intro l _ hl
    rw [if_neg (fun h => hl h), star_zero, zero_mul]
  · simp

lemma permMat_mul_conjTranspose (π : Equiv.Perm (Fin k)) :
    (permMat π : Matrix (Fin k → γ) (Fin k → γ) ℂ) * (permMat π)ᴴ = 1 :=
  mul_eq_one_comm.mp (permMat_conjTranspose_mul π)

lemma tpow_perm (π : Equiv.Perm (Fin k)) (X : Matrix γ γ ℂ) :
    permMat π * tpow k X * (permMat π)ᴴ = tpow k X := by
  ext i j
  rw [permMat_conj_apply]
  simp only [tpow, Matrix.of_apply, Function.comp]
  exact Equiv.prod_comp π (fun t => X (i t) (j t))

end Perm

section PPerm

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

lemma almostProj_perm (r : ℕ) (φ : α → ℂ) (π : Equiv.Perm (Fin k)) :
    permMat π * almostProj k r φ * (permMat π)ᴴ = almostProj k r φ := by
  ext i j
  rw [permMat_conj_apply, almostProj_eq, Matrix.sum_apply, Matrix.sum_apply]
  apply Finset.sum_nbij' (fun S => S.map π.toEmbedding) (fun S => S.map π.symm.toEmbedding)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hS ⊢
    exact hS
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map] at hS ⊢
    exact hS
  · intro S _
    ext t; simp
  · intro S _
    ext t; simp
  · intro S _
    simp only [Qp, prodOp_apply, Function.comp]
    rw [← Equiv.prod_comp π.symm]
    apply Finset.prod_congr rfl
    intro t _
    simp only [Equiv.apply_symm_apply, Finset.mem_map_equiv, Equiv.symm_symm]

end PPerm

section AlmostSet

variable {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}

lemma siteSplit_fst (m : ℕ) (hm : m ≤ k) (q : Fin k → β) :
    (siteSplit β m k hm q).1 = fun s => q ((finCongr (by omega : k = m + (k - m))).symm (finSumFinEquiv (Sum.inl s))) := rfl

lemma siteSplit_snd (m : ℕ) (hm : m ≤ k) (q : Fin k → β) :
    (siteSplit β m k hm q).2 = fun s => q ((finCongr (by omega : k = m + (k - m))).symm (finSumFinEquiv (Sum.inr s))) := rfl

lemma permMat_mulVec_apply (π : Equiv.Perm (Fin k)) (f : (Fin k → β) → ℂ) (i : Fin k → β) :
    (permMat π *ᵥ f) i = f (i ∘ π) := by
  simp only [mulVec, dotProduct, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (i ∘ π)]
  · rw [if_pos (by ext t; simp)]
  · intro j _ hj
    rw [if_neg]
    intro h; apply hj; rw [h]; ext t; simp
  · simp

lemma prodVec_mem_almostSet (r : ℕ) (hrk : r ≤ k) (φ : β → ℂ) (S : Finset (Fin k)) (hS : S.card ≤ r)
    (u : Fin k → β → ℂ) (hu : ∀ t, t ∉ S → u t = φ) :
    (fun p : Fin k → β × Fin 1 => prodVec u (fun t => (p t).1)) ∈ almostSet k r (fun x : β × Fin 1 => φ x.1) := by
  -- enlarge S to size r
  obtain ⟨S', hSS', hS'card⟩ := Finset.exists_superset_card_eq hS (by rw [Fintype.card_fin]; exact hrk)
  have hu' : ∀ t, t ∉ S' → u t = φ := fun t ht => hu t (fun h => ht (hSS' h))
  set m := k - r with hm
  have hmk : m ≤ k := Nat.sub_le k r
  have hk : k = m + (k - m) := by omega
  set ε : Fin k ≃ Fin m ⊕ Fin (k - m) := (finCongr hk).trans finSumFinEquiv.symm with hε
  have hc1 : Fintype.card {t : Fin k // t ∉ S'} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS'card]
  have hc2 : Fintype.card {t : Fin k // ¬ t ∉ S'} = k - m := by
    simp only [not_not]
    rw [Fintype.card_coe, hS'card]; omega
  set e₁ : {t : Fin k // t ∉ S'} ≃ Fin m := Fintype.equivFinOfCardEq hc1
  set e₂ : {t : Fin k // ¬ t ∉ S'} ≃ Fin (k - m) := Fintype.equivFinOfCardEq hc2
  set π : Equiv.Perm (Fin k) := ε.trans ((Equiv.sumCongr e₁ e₂).symm.trans (Equiv.sumCompl (fun t => t ∉ S'))) with hπ
  have hπ1 : ∀ s : Fin m, π (ε.symm (Sum.inl s)) ∉ S' := by
    intro s
    simp only [hπ, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact (e₁.symm s).2
  refine ⟨π, fun y => ∏ s' : Fin (k - m), u (π (ε.symm (Sum.inr s'))) (y s').1, ?_⟩
  funext p
  rw [permMat_mulVec_apply]
  simp only [phiTensorOmega, vkronSites, vtpow, siteSplit_fst, siteSplit_snd, prodVec]
  rw [← Equiv.prod_comp π]
  rw [← Equiv.prod_comp ε.symm, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro s _
    rw [hu' _ (hπ1 s)]
    rfl

end AlmostSet

section RangeP

variable {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}

lemma prodVec_smul (c : Fin k → ℂ) (v : Fin k → β → ℂ) :
    prodVec (fun t => c t • v t) = (∏ t, c t) • prodVec v := by
  funext i
  simp only [prodVec, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma single_eq_prodVec (i : Fin k → β) :
    (Pi.single i 1 : (Fin k → β) → ℂ) = prodVec (fun t => (Pi.single (i t) 1 : β → ℂ)) := by
  funext j
  simp only [prodVec, Pi.single_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, j t ≠ i t := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)).symm

lemma proj_mulVec_single (φ : β → ℂ) (a : β) :
    proj φ *ᵥ (Pi.single a 1 : β → ℂ) = star (φ a) • φ := by
  funext x
  simp only [proj, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.smul_apply, smul_eq_mul]
  ring

lemma range_P_subset (r : ℕ) (hrk : r ≤ k) (φ : β → ℂ) (u : (Fin k → β) → ℂ)
    (hu : almostProj k r φ *ᵥ u = u) :
    (fun p : Fin k → β × Fin 1 => u (fun t => (p t).1)) ∈
      Submodule.span ℂ (almostSet k r (fun x : β × Fin 1 => φ x.1)) := by
  set Tr : ((Fin k → β) → ℂ) → ((Fin k → β × Fin 1) → ℂ) := fun u p => u (fun t => (p t).1) with hTr
  have hTr_add : ∀ u v, Tr (u + v) = Tr u + Tr v := fun u v => rfl
  have hTr_smul : ∀ (c : ℂ) u, Tr (c • u) = c • Tr u := fun c u => rfl
  have hTr_sum : ∀ (s : Finset (Finset (Fin k))) (f : Finset (Fin k) → (Fin k → β) → ℂ),
      Tr (∑ i ∈ s, f i) = ∑ i ∈ s, Tr (f i) := by
    intro s f
    funext p
    simp only [hTr, Finset.sum_apply]
  have hTr_sum' : ∀ (s : Finset (Fin k → β)) (f : (Fin k → β) → (Fin k → β) → ℂ),
      Tr (∑ i ∈ s, f i) = ∑ i ∈ s, Tr (f i) := by
    intro s f
    funext p
    simp only [hTr, Finset.sum_apply]
  -- each column of each Q_S lies in the span
  have hcol : ∀ S : Finset (Fin k), S.card ≤ r → ∀ i : Fin k → β,
      Tr (Qp φ S *ᵥ Pi.single i 1) ∈ Submodule.span ℂ (almostSet k r (fun x : β × Fin 1 => φ x.1)) := by
    intro S hS i
    unfold Qp
    rw [single_eq_prodVec, prodOp_mulVec]
    have e : (fun t => (if t ∈ S then 1 - proj φ else proj φ) *ᵥ (Pi.single (i t) 1 : β → ℂ)) =
        fun t => (if t ∈ S then (1 : ℂ) else star (φ (i t))) •
          (if t ∈ S then (1 - proj φ) *ᵥ (Pi.single (i t) 1 : β → ℂ) else φ) := by
      funext t
      split_ifs
      · rw [one_smul]
      · rw [proj_mulVec_single]
    rw [e, prodVec_smul, hTr_smul]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact prodVec_mem_almostSet r hrk φ S hS _ (fun t ht => if_neg ht)
  have hdecomp : u = ∑ i : Fin k → β, u i • (Pi.single i 1 : (Fin k → β) → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have : Tr u = Tr (almostProj k r φ *ᵥ u) := by rw [hu]
  show Tr u ∈ _
  rw [this, almostProj_eq, Matrix.sum_mulVec, hTr_sum]
  apply Submodule.sum_mem
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rw [hdecomp, Matrix.mulVec_sum, hTr_sum']
  apply Submodule.sum_mem
  intro i _
  rw [Matrix.mulVec_smul, hTr_smul]
  exact Submodule.smul_mem _ _ (hcol S hS i)

end RangeP

section AlmostIID

variable {β : Type*} [Fintype β] [DecidableEq β] {k : ℕ}

theorem isAlmostIID_of (r : ℕ) (hrk : r ≤ k) (φ : β → ℂ) (hφ : IsUnitVec φ)
    (ωh : Matrix (Fin k → β) (Fin k → β) ℂ) (hst : IsState ωh) (hperm : IsPermInvariant ωh)
    (hsupp : almostProj k r φ * ωh = ωh) : IsAlmostIID k r (proj φ) ωh := by
  set E : (Fin k → β × Fin 1) ≃ (Fin k → β) := Equiv.arrowCongr (Equiv.refl _) (Equiv.prodUnique β (Fin 1)) with hE
  have hEapp : ∀ p, E p = fun t => (p t).1 := fun p => rfl
  set ρext : Matrix (Fin k → β × Fin 1) (Fin k → β × Fin 1) ℂ :=
    Matrix.of fun p q => ωh (fun t => (p t).1) (fun t => (q t).1) with hρ
  refine ⟨1, fun x => φ x.1, ρext, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unit vector
    unfold IsUnitVec at hφ ⊢
    rw [Fintype.sum_prod_type]
    simpa using hφ
  · -- purification
    ext i j
    simp [ptraceR, proj, vecMulVec_apply]
  · -- state
    refine ⟨?_, ?_⟩
    · have := hst.1.submatrix (fun p : Fin k → β × Fin 1 => fun t => (p t).1)
      exact this
    · rw [← hst.2]
      simp only [trace, diag, hρ, Matrix.of_apply]
      exact Equiv.sum_comp E (fun q => ωh q q)
  · -- marginal
    ext i j
    rw [ptraceSitesR_apply]
    simp only [hρ, Matrix.of_apply, regroup_symm_apply]
    rw [Fintype.sum_unique]
  · -- permutation invariance
    intro π
    ext p q
    rw [permMat_conj_apply]
    simp only [hρ, Matrix.of_apply]
    have := congrFun (congrFun (hperm π) (fun t => (p t).1)) (fun t => (q t).1)
    rw [permMat_conj_apply] at this
    exact this
  · -- support
    intro v hv
    obtain ⟨w, rfl⟩ := hv
    set w' : (Fin k → β) → ℂ := fun q => w (E.symm q)
    have hv' : Matrix.toLin' ρext w = fun p : Fin k → β × Fin 1 => (ωh *ᵥ w') (fun t => (p t).1) := by
      funext p
      rw [Matrix.toLin'_apply]
      simp only [mulVec, dotProduct, hρ, Matrix.of_apply]
      rw [← Equiv.sum_comp E.symm]
      apply Finset.sum_congr rfl
      intro q _
      congr 2
    rw [hv']
    apply range_P_subset r hrk φ
    rw [Matrix.mulVec_mulVec, hsupp]

end AlmostIID

end P2Aux

namespace HaarAux

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable instance instBorelMatrix : BorelSpace (Matrix α α ℂ) :=
  inferInstanceAs (BorelSpace (α → α → ℂ))

lemma unitary_entry_le (U : Matrix.unitaryGroup α ℂ) (i j : α) : ‖(U : Matrix α α ℂ) i j‖ ≤ 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) j
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have h2 : ∑ x, ‖(U : Matrix α α ℂ) x j‖ ^ 2 = 1 := by
    have : ∀ x, star ((U : Matrix α α ℂ) x j) * (U : Matrix α α ℂ) x j = ((‖(U : Matrix α α ℂ) x j‖ ^ 2 : ℝ) : ℂ) := by
      intro x; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [this] at h
    exact_mod_cast h
  have h3 : ‖(U : Matrix α α ℂ) i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => ‖(U : Matrix α α ℂ) x j‖ ^ 2) (fun x _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((U : Matrix α α ℂ) i j)]

instance instCompactUnitary : CompactSpace (Matrix.unitaryGroup α ℂ) := by
  apply isCompact_iff_compactSpace.mp
  have hK : IsCompact ((Set.pi Set.univ (fun _ : α => Set.pi Set.univ (fun _ : α => Metric.closedBall (0 : ℂ) 1))) :
      Set (Matrix α α ℂ)) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_closedBall 0 1))
  apply hK.of_isClosed_subset (isClosed_unitary (R := Matrix α α ℂ))
  intro U hU
  simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_true_left]
  intro i j
  exact unitary_entry_le ⟨U, hU⟩ i j

noncomputable def haarU : Measure (Matrix.unitaryGroup α ℂ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup α ℂ))

lemma haarU_isHaar : IsHaarUnitary (haarU (α := α)) := by
  refine ⟨⟨?_⟩, ?_⟩
  · unfold haarU
    have := Measure.haarMeasure_self (G := Matrix.unitaryGroup α ℂ) (K₀ := ⊤)
    simpa using this
  · intro V s hs
    unfold haarU
    rw [← Measure.map_apply (measurable_const_mul V) hs, map_mul_left_eq_self]

lemma unitary_col_unit (U : Matrix.unitaryGroup α ℂ) (j : α) :
    IsUnitVec (fun a => (U : Matrix α α ℂ) a j) := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) j
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have : ∀ x, star ((U : Matrix α α ℂ) x j) * (U : Matrix α α ℂ) x j = ((‖(U : Matrix α α ℂ) x j‖ ^ 2 : ℝ) : ℂ) := by
    intro x; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [this] at h
  unfold IsUnitVec
  exact_mod_cast h

noncomputable def unifPure [Nonempty α] : Measure (α → ℂ) :=
  (haarU (α := α)).map (fun U : Matrix.unitaryGroup α ℂ => (U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1)

lemma cont_f [Nonempty α] : Continuous (fun U : Matrix.unitaryGroup α ℂ =>
    (U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) (1 : ℂ)) := by
  apply continuous_pi; intro a
  simp only [mulVec, dotProduct]
  apply continuous_finset_sum; intro b _
  apply Continuous.mul _ continuous_const
  exact continuous_subtype_val.matrix_elem a b

lemma unifPure_isUniform [Nonempty α] : IsUniformPure (unifPure (α := α)) := by
  have hH := haarU_isHaar (α := α)
  haveI := hH.1
  have hf := cont_f (α := α)
  refine ⟨?_, ?_, ?_⟩
  · unfold unifPure
    exact Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  · unfold unifPure
    have hmeas : MeasurableSet {v : α → ℂ | IsUnitVec v} := by
      unfold IsUnitVec
      apply measurableSet_eq_fun _ measurable_const
      apply Finset.measurable_sum; intro a _
      exact ((continuous_apply a).norm.pow 2).measurable
    rw [ae_map_iff hf.measurable.aemeasurable hmeas]
    apply Filter.Eventually.of_forall
    intro U
    have h1 : (U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1 =
        fun a => (U : Matrix α α ℂ) a (Classical.arbitrary α) := by
      funext a; simp [mulVec, dotProduct, Pi.single_apply]
    show IsUnitVec ((U : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1)
    rw [h1]; exact unitary_col_unit U _
  · intro U s hs
    unfold unifPure
    have hU : Measurable (fun v : α → ℂ => (U : Matrix α α ℂ) *ᵥ v) := by
      apply Continuous.measurable
      apply continuous_pi; intro a
      simp only [mulVec, dotProduct]
      exact continuous_finset_sum _ (fun b _ => continuous_const.mul (continuous_apply b))
    rw [Measure.map_apply hf.measurable (hU hs), Measure.map_apply hf.measurable hs]
    have : (fun V : Matrix.unitaryGroup α ℂ => (V : Matrix α α ℂ) *ᵥ Pi.single (Classical.arbitrary α) 1) ⁻¹'
        ((fun v => (U : Matrix α α ℂ) *ᵥ v) ⁻¹' s) =
        (fun V => U * V) ⁻¹' ((fun V : Matrix.unitaryGroup α ℂ => (V : Matrix α α ℂ) *ᵥ
          Pi.single (Classical.arbitrary α) 1) ⁻¹' s) := by
      ext V
      simp only [Set.mem_preimage, Matrix.UnitaryGroup.mul_apply, Matrix.mulVec_mulVec]
    rw [this, hH.2 U _ (hf.measurable hs)]

end HaarAux

namespace T4Aux

open L1Aux L2Aux C1Aux

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sum_Qp_all {k : ℕ} (φ : α → ℂ) :
    ∑ S : Finset (Fin k), P2Aux.Qp φ S = (1 : Matrix (Fin k → α) (Fin k → α) ℂ) := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [P2Aux.Qp, P2Aux.prodOp_apply]
  have h := Finset.prod_add (fun t => (1 - proj φ) (i t) (j t)) (fun t => proj φ (i t) (j t))
    (Finset.univ : Finset (Fin k))
  have h2 : ∀ S : Finset (Fin k), ∏ t, (if t ∈ S then (1 - proj φ) (i t) (j t) else proj φ (i t) (j t)) =
      (∏ t ∈ S, (1 - proj φ) (i t) (j t)) * ∏ t ∈ Finset.univ \ S, proj φ (i t) (j t) := by
    intro S
    have : ∀ t, (if t ∈ S then 1 - proj φ else proj φ) (i t) (j t) =
        if t ∈ S then (1 - proj φ) (i t) (j t) else proj φ (i t) (j t) := fun t => by split_ifs <;> rfl
    rw [Finset.prod_ite]
    congr 1
    · apply Finset.prod_congr (by ext; simp) (fun _ _ => rfl)
    · apply Finset.prod_congr (by ext; simp) (fun _ _ => rfl)
  have h3 : ∀ S : Finset (Fin k), ∏ t, (if t ∈ S then 1 - proj φ else proj φ) (i t) (j t) =
      ∏ t, (if t ∈ S then (1 - proj φ) (i t) (j t) else proj φ (i t) (j t)) := by
    intro S; apply Finset.prod_congr rfl; intro t _; split_ifs <;> rfl
  simp_rw [h3, h2]
  rw [← Finset.powerset_univ, ← h]
  simp only [Matrix.sub_apply, sub_add_cancel]
  rw [one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by by_contra hc; push Not at hc; exact hij (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [one_apply, if_neg ht])

lemma sum_defectProj {k : ℕ} (φ : α → ℂ) :
    ∑ j ∈ Finset.range (k + 1), defectProj k j φ = (1 : Matrix (Fin k → α) (Fin k → α) ℂ) := by
  have h := P2Aux.almostProj_eq (k := k) k φ
  unfold almostProj at h
  rw [h, ← sum_Qp_all φ]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro S _ hS
  exfalso; apply hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := Finset.card_le_univ S
  rwa [Fintype.card_fin] at this

lemma cont_proj : Continuous (fun φ : α → ℂ => proj φ) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  simp only [proj, vecMulVec_apply, Pi.star_apply]
  exact (continuous_apply i).mul (continuous_apply j).star

lemma cont_defectProj (k j : ℕ) : Continuous (fun φ : α → ℂ => defectProj k j φ) := by
  apply continuous_pi; intro i; apply continuous_pi; intro i'
  simp only [defectProj, Matrix.sum_apply, Matrix.of_apply]
  apply continuous_finset_sum; intro S _
  apply continuous_finset_prod; intro t _
  split_ifs
  · exact (continuous_const.sub cont_proj).matrix_elem _ _
  · exact cont_proj.matrix_elem _ _

lemma cont_almostProj (k r : ℕ) : Continuous (fun φ : α → ℂ => almostProj k r φ) := by
  unfold almostProj
  exact continuous_finset_sum _ (fun j _ => cont_defectProj k j)

lemma matInt_sum {ι κ : Type*} [Fintype ι] (μ : Measure (α → ℂ)) (s : Finset κ)
    (A : κ → (α → ℂ) → Matrix ι ι ℂ) (hA : ∀ j ∈ s, ∀ a b, Integrable (fun φ => A j φ a b) μ) :
    matInt μ (fun φ => ∑ j ∈ s, A j φ) = ∑ j ∈ s, matInt μ (A j) := by
  ext a b
  show ∫ φ, (∑ j ∈ s, A j φ) a b ∂μ = (∑ j ∈ s, matInt μ (A j)) a b
  simp only [Matrix.sum_apply]
  rw [integral_finset_sum _ (fun j hj => hA j hj a b)]
  rfl

lemma trace_ptraceLast {n k : ℕ} (hkn : k ≤ n) (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    (ptraceLast hkn M).trace = M.trace := by
  unfold ptraceLast
  have h1 : ∀ N : Matrix ((Fin k → α) × (Fin (n - k) → α)) ((Fin k → α) × (Fin (n - k) → α)) ℂ,
      (ptraceR N).trace = N.trace := by
    intro N; simp only [trace, diag, ptraceR, Matrix.of_apply, Fintype.sum_prod_type]
  rw [h1]
  simp only [trace, diag, reindex_apply, submatrix_apply]
  exact Equiv.sum_comp (siteSplit α k n hkn).symm (fun p => M p p)

lemma trace_proj_unit {ι : Type*} [Fintype ι] (v : ι → ℂ) (hv : IsUnitVec v) : (proj v).trace = 1 := by
  unfold IsUnitVec at hv
  simp only [trace, diag, proj, vecMulVec_apply, Pi.star_apply]
  have : ∀ p, v p * star (v p) = ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
    intro p; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [this]
  rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]

lemma lemma2_partial [Nonempty α] (n k : ℕ) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hsym : IsSymVec Ψ)
    (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ k) :
    (symDim (Fintype.card α) (n - k) : ℂ) •
        matInt μφ (fun φ => (∑ j ∈ s, defectProj k j φ) * postsel hkn (proj Ψ) φ) =
      ((∑ j ∈ s, pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) ∧
    (symDim (Fintype.card α) (n - k) : ℂ) •
        matInt μφ (fun φ => postsel hkn (proj Ψ) φ * ∑ j ∈ s, defectProj k j φ) =
      ((∑ j ∈ s, pCoef (Fintype.card α) n k j : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) := by
  haveI := hμ.1
  have hint1 : ∀ j ∈ s, ∀ a b, Integrable (fun φ => (defectProj k j φ * postsel hkn (proj Ψ) φ) a b) μφ :=
    fun j _ a b => integrable_of_cont μφ hμ.2.1 _
      (cont_entry ((cont_defectProj k j).matrix_mul (cont_postsel hkn (proj Ψ))) a b)
  have hint2 : ∀ j ∈ s, ∀ a b, Integrable (fun φ => (postsel hkn (proj Ψ) φ * defectProj k j φ) a b) μφ :=
    fun j _ a b => integrable_of_cont μφ hμ.2.1 _
      (cont_entry ((cont_postsel hkn (proj Ψ)).matrix_mul (cont_defectProj k j)) a b)
  constructor
  · simp_rw [Finset.sum_mul]
    rw [matInt_sum μφ s (fun j φ => defectProj k j φ * postsel hkn (proj Ψ) φ) hint1, Finset.smul_sum]
    rw [Finset.sum_congr rfl (fun j hj => (L2Aux.lemma2_main n k j (hs j hj) hkn Ψ hsym μφ hμ).1)]
    rw [← Finset.sum_smul]; push_cast; rfl
  · simp_rw [Finset.mul_sum]
    rw [matInt_sum μφ s (fun j φ => postsel hkn (proj Ψ) φ * defectProj k j φ) hint2, Finset.smul_sum]
    rw [Finset.sum_congr rfl (fun j hj => (L2Aux.lemma2_main n k j (hs j hj) hkn Ψ hsym μφ hμ).2.1)]
    rw [← Finset.sum_smul]; push_cast; rfl

lemma sum_pCoef [Nonempty α] (n k : ℕ) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    ∑ j ∈ Finset.range (k + 1), pCoef (Fintype.card α) n k j = 1 := by
  have h := (lemma2_partial n k hkn Ψ hsym μφ hμ (Finset.range (k + 1))
    (fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).1
  simp_rw [sum_defectProj, Matrix.one_mul] at h
  rw [(L2Aux.lemma2_main n k 0 (Nat.zero_le _) hkn Ψ hsym μφ hμ).2.2] at h
  have htr := congrArg Matrix.trace h
  rw [trace_smul, trace_ptraceLast, trace_proj_unit Ψ hΨ, smul_eq_mul, mul_one] at htr
  exact_mod_cast htr.symm

lemma sum_le_r [Nonempty α] (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμ : IsUniformPure μφ) :
    ∑ j ∈ Finset.range (r + 1), pCoef (Fintype.card α) n k j = 1 - epsPure (Fintype.card α) n k r := by
  have h := sum_pCoef n k hkn Ψ hΨ hsym μφ hμ
  unfold epsPure
  rw [← h, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (r + 1)) (by omega : r + 1 ≤ k + 1)]
  have : Finset.Ico (r + 1) (k + 1) = Finset.Ioc r k := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Ioc]; omega
  rw [this]; ring

section XPerm

variable {n k : ℕ}

/-- Lift of a permutation of the first block. -/
def liftPerm (hkn : k ≤ n) (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  (εs hkn).trans ((Equiv.sumCongr π (Equiv.refl _)).trans (εs hkn).symm)

lemma split_symm_comp (hkn : k ≤ n) (π : Equiv.Perm (Fin k)) (i : Fin k → α) (x : Fin (n - k) → α) :
    (siteSplit α k n hkn).symm (i ∘ π, x) = (siteSplit α k n hkn).symm (i, x) ∘ liftPerm hkn π := by
  apply (siteSplit α k n hkn).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext s
    rw [siteSplit_fst']
    simp only [Function.comp, liftPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.coe_refl]
    have := congrFun (congrArg Prod.fst ((siteSplit α k n hkn).apply_symm_apply (i, x))) (π s)
    rw [siteSplit_fst'] at this
    exact this.symm
  · funext s
    rw [siteSplit_snd']
    simp only [Function.comp, liftPerm, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.coe_refl, id]
    have := congrFun (congrArg Prod.snd ((siteSplit α k n hkn).apply_symm_apply (i, x))) s
    rw [siteSplit_snd'] at this
    exact this.symm

lemma sym_apply (Ψ : (Fin n → α) → ℂ) (hsym : IsSymVec Ψ) (σ : Equiv.Perm (Fin n)) (q : Fin n → α) :
    Ψ (q ∘ σ) = Ψ q := by
  have := congrFun (hsym σ) q
  rw [P2Aux.permMat_mulVec_apply] at this
  exact this

lemma X_perm (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hsym : IsSymVec Ψ) (φ : α → ℂ) (π : Equiv.Perm (Fin k)) :
    permMat π * postsel hkn (proj Ψ) φ * (permMat π)ᴴ = postsel hkn (proj Ψ) φ := by
  ext i j
  rw [P2Aux.permMat_conj_apply]
  simp only [postsel, Matrix.of_apply, proj, vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rw [split_symm_comp, split_symm_comp, sym_apply Ψ hsym, sym_apply Ψ hsym]

end XPerm

section Bound

lemma descF_ratio (k n j : ℕ) (hkn : k ≤ n) :
    (k.descFactorial j : ℝ) * (n : ℝ) ^ j ≤ (n.descFactorial j : ℝ) * (k : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    push_cast
    by_cases hj : j ≤ k
    · have h1 : ((k - j : ℕ) : ℝ) * n ≤ ((n - j : ℕ) : ℝ) * k := by
        rw [Nat.cast_sub hj, Nat.cast_sub (hj.trans hkn)]
        have : (k : ℝ) ≤ n := by exact_mod_cast hkn
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have h2 : (0 : ℝ) ≤ (k.descFactorial j : ℝ) * (n : ℝ) ^ j := by positivity
      have h3 : (0 : ℝ) ≤ ((k - j : ℕ) : ℝ) * n := by positivity
      calc ((k - j : ℕ) : ℝ) * (k.descFactorial j : ℝ) * ((n : ℝ) ^ j * n)
          = (((k - j : ℕ) : ℝ) * n) * ((k.descFactorial j : ℝ) * (n : ℝ) ^ j) := by ring
        _ ≤ (((n - j : ℕ) : ℝ) * k) * ((n.descFactorial j : ℝ) * (k : ℝ) ^ j) :=
          mul_le_mul h1 ih h2 (by positivity)
        _ = _ := by ring
    · rw [show k - j = 0 by omega]; push_cast; simp only [zero_mul]; positivity

lemma choose_ratio_le (k n j : ℕ) (hkn : k ≤ n) (hn : 0 < n) :
    (Nat.choose k j : ℝ) / Nat.choose n j ≤ ((k : ℝ) / n) ^ j := by
  rcases Nat.lt_or_ge n j with hj | hj
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < j)]; simp; positivity
  · have hnj : (0 : ℝ) < Nat.choose n j := by exact_mod_cast Nat.choose_pos hj
    have hn' : (0 : ℝ) < (n : ℝ) ^ j := by positivity
    rw [div_le_iff₀ hnj, div_pow, div_mul_eq_mul_div, le_div_iff₀ hn']
    have h := descF_ratio k n j hkn
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
    push_cast at h
    have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    have h2 : (j.factorial : ℝ) * ((k.choose j : ℝ) * (n : ℝ) ^ j) ≤ (j.factorial : ℝ) * ((k : ℝ) ^ j * (n.choose j : ℝ)) := by
      nlinarith [h]
    exact le_of_mul_le_mul_left h2 hf

lemma hockey (E k : ℕ) : ∑ j ∈ Finset.range (k + 1), (Nat.choose (E + j) j : ℝ) = Nat.choose (E + k + 1) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rw [show E + (k + 1) + 1 = (E + k + 1) + 1 by ring, Nat.choose_succ_succ (E + k + 1) k]
    push_cast
    rw [show E + (k + 1) = E + k + 1 by ring]

lemma choose_le_pow (m E : ℕ) : (Nat.choose (m + E) E : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    have hrec := C1Aux.choose_rec m E
    have hE : (0 : ℝ) < E + 1 := by positivity
    have : (Nat.choose (m + (E + 1)) (E + 1) : ℝ) = (m + E + 1) * Nat.choose (m + E) E / (E + 1) := by
      field_simp; linarith
    rw [this, pow_succ, div_le_iff₀ hE]
    push_cast
    have h1 : ((m : ℝ) + E + 1) ≤ ((m : ℝ) + 1) * (E + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) E]
    have h2 : (0 : ℝ) ≤ Nat.choose (m + E) E := by positivity
    push_cast at ih
    calc ((m : ℝ) + E + 1) * Nat.choose (m + E) E ≤ ((m : ℝ) + 1) * (E + 1) * ((m + 1 : ℝ) ^ E) :=
          mul_le_mul h1 ih h2 (by positivity)
      _ = _ := by ring

end Bound

lemma expBound_nonneg (D n k r : ℕ) : 0 ≤ expBound D n k r := by
  unfold expBound; positivity

lemma eps_bound (D n k r : ℕ) (hD : 1 ≤ D) (hrk : r ≤ k) (hkn : k ≤ n) :
    epsPure D n k r ≤ expBound D n k r := by
  rcases Nat.eq_or_lt_of_le hD with hD1 | hD2
  · -- D = 1: all terms vanish
    subst hD1
    have : epsPure 1 n k r = 0 := by
      unfold epsPure
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_Ioc] at hj
      unfold pCoef
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 + j - 2 < j)]
      simp
    rw [this]; exact expBound_nonneg _ _ _ _
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hk : k = 0 := by omega
    subst hk
    have : epsPure D 0 0 r = 0 := by
      unfold epsPure
      rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    rw [this]; exact expBound_nonneg _ _ _ _
  obtain ⟨E, rfl⟩ : ∃ E, D = E + 2 := ⟨D - 2, by omega⟩
  set a : ℝ := (symDim (E + 2) (n - k) : ℝ) with ha
  set b : ℝ := (symDim (E + 2) n : ℝ) with hb
  set q : ℝ := (k : ℝ) / n with hq
  have hbpos : 0 < b := by
    rw [hb]; unfold symDim; exact_mod_cast Nat.choose_pos (by omega)
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hn']; exact_mod_cast hkn
  have hterm : ∀ j ∈ Finset.Ioc r k, pCoef (E + 2) n k j ≤ a / b * q ^ (r + 1) * (Nat.choose (E + j) j : ℝ) := by
    intro j hj
    rw [Finset.mem_Ioc] at hj
    unfold pCoef
    rw [show E + 2 + j - 2 = E + j by omega]
    have h1 := choose_ratio_le k n j hkn hn
    have h2 : q ^ j ≤ q ^ (r + 1) := pow_le_pow_of_le_one hq0 hq1 (by omega)
    have h3 : (0 : ℝ) ≤ a / b := by positivity
    have h4 : (0 : ℝ) ≤ (Nat.choose (E + j) j : ℝ) := by positivity
    rw [← ha, ← hb]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) h3
    exact mul_le_mul_of_nonneg_right this h4
  have hsum1 : epsPure (E + 2) n k r ≤ a / b * q ^ (r + 1) * ∑ j ∈ Finset.Ioc r k, (Nat.choose (E + j) j : ℝ) := by
    unfold epsPure
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsum2 : ∑ j ∈ Finset.Ioc r k, (Nat.choose (E + j) j : ℝ) ≤ Nat.choose (E + k + 1) k := by
    rw [← hockey]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; rw [Finset.mem_Ioc] at hj; rw [Finset.mem_range]; omega
    · intro j _ _; positivity
  have hdk : (Nat.choose (E + k + 1) k : ℝ) ≤ b := by
    rw [hb]; unfold symDim
    rw [show n + (E + 2) - 1 = n + E + 1 by omega, show E + 2 - 1 = E + 1 by omega]
    rw [show E + k + 1 = k + (E + 1) by ring, Nat.choose_symm_add]
    exact_mod_cast Nat.choose_le_choose (E + 1) (by omega : k + (E + 1) ≤ n + E + 1)
  have hstep : epsPure (E + 2) n k r ≤ a * q ^ (r + 1) := by
    have hpos : (0 : ℝ) ≤ a / b * q ^ (r + 1) := by positivity
    calc epsPure (E + 2) n k r ≤ a / b * q ^ (r + 1) * ∑ j ∈ Finset.Ioc r k, (Nat.choose (E + j) j : ℝ) := hsum1
      _ ≤ a / b * q ^ (r + 1) * b := mul_le_mul_of_nonneg_left (hsum2.trans hdk) hpos
      _ = a * q ^ (r + 1) := by field_simp
  have hapow : a ≤ ((n - k + 1 : ℕ) : ℝ) ^ (E + 2 - 1) := by
    rw [ha]; unfold symDim
    rw [show n - k + (E + 2) - 1 = (n - k) + (E + 1) by omega, show E + 2 - 1 = E + 1 by omega]
    exact choose_le_pow (n - k) (E + 1)
  have hqexp : q ^ (r + 1) ≤ Real.exp (-(((n - k : ℕ) : ℝ) * ((r : ℝ) + 1) / (n : ℝ))) := by
    have h1 : q ≤ Real.exp (-(((n - k : ℕ) : ℝ) / n)) := by
      have := Real.add_one_le_exp (-(((n - k : ℕ) : ℝ) / n))
      have hq' : q = -(((n - k : ℕ) : ℝ) / n) + 1 := by
        rw [hq, Nat.cast_sub hkn]; field_simp; ring
      rw [hq']; exact this
    calc q ^ (r + 1) ≤ (Real.exp (-(((n - k : ℕ) : ℝ) / n))) ^ (r + 1) := pow_le_pow_left₀ hq0 h1 _
      _ = Real.exp (-(((n - k : ℕ) : ℝ) * ((r : ℝ) + 1) / (n : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  unfold expBound
  calc epsPure (E + 2) n k r ≤ a * q ^ (r + 1) := hstep
    _ ≤ ((n - k + 1 : ℕ) : ℝ) ^ (E + 2 - 1) * Real.exp (-(((n - k : ℕ) : ℝ) * ((r : ℝ) + 1) / (n : ℝ))) :=
      mul_le_mul hapow hqexp (by positivity) (by positivity)

section Construction

variable {n k : ℕ}

lemma tpow_state (φ : α → ℂ) (hφ : IsUnitVec φ) : IsState (tpow k (proj φ)) := by
  constructor
  · rw [tpow_proj_eq]; exact proj_psd _
  · rw [P2Aux.tpow_eq_prodOp, P2Aux.trace_prodOp]
    simp [trace_proj_unit φ hφ]

lemma P_tpow (r : ℕ) (φ : α → ℂ) (hφ : IsUnitVec φ) :
    almostProj k r φ * tpow k (proj φ) = tpow k (proj φ) := by
  rw [tpow_proj_eq]
  unfold proj
  rw [Matrix.mul_vecMulVec]
  congr 1
  rw [P2Aux.vtpow_eq_prodVec]
  exact P2Aux.almostProj_prodVec r φ hφ _ ∅ (by simp) (fun t _ => rfl)

lemma tpow_almostIID (r : ℕ) (hrk : r ≤ k) (φ : α → ℂ) (hφ : IsUnitVec φ) :
    IsAlmostIID k r (proj φ) (tpow k (proj φ)) :=
  P2Aux.isAlmostIID_of r hrk φ hφ _ (tpow_state φ hφ) (fun π => P2Aux.tpow_perm π _) (P_tpow r φ hφ)

lemma conj_mul3 (π : Equiv.Perm (Fin k)) (A B C : Matrix (Fin k → α) (Fin k → α) ℂ) :
    permMat π * (A * B * C) * (permMat π)ᴴ =
      (permMat π * A * (permMat π)ᴴ) * (permMat π * B * (permMat π)ᴴ) * (permMat π * C * (permMat π)ᴴ) := by
  have h := P2Aux.permMat_conjTranspose_mul (γ := α) π
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (permMat π)ᴴ (permMat π), h, Matrix.one_mul,
    ← Matrix.mul_assoc (permMat π)ᴴ (permMat π), h, Matrix.one_mul]

lemma Z_psd (hkn : k ≤ n) (r : ℕ) (Ψ : (Fin n → α) → ℂ) (φ : α → ℂ) :
    (almostProj k r φ * postsel hkn (proj Ψ) φ * almostProj k r φ).PosSemidef := by
  have hX : (postsel hkn (proj Ψ) φ).PosSemidef := by rw [postsel_proj]; exact proj_psd _
  have := hX.mul_mul_conjTranspose_same (almostProj k r φ)
  rwa [P2Aux.almostProj_herm] at this

lemma psd_trace_re {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (M.trace : ℂ) = ((M.trace.re : ℝ) : ℂ) ∧ 0 ≤ M.trace.re := by
  have h := hM.trace_nonneg
  rw [Complex.nonneg_iff] at h
  exact ⟨Complex.ext (by simp) (by simp [h.2.symm]), h.1⟩

lemma psd_zero_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    (h : M.trace.re = 0) : M = 0 := by
  have h1 := (psd_trace_re hM).1
  rw [h, Complex.ofReal_zero] at h1
  exact (hM.trace_eq_zero_iff).mp h1

lemma matInt_density {ι : Type*} [Fintype ι] (μ : Measure (α → ℂ)) (f : (α → ℂ) → ℝ)
    (hf : Continuous f) (hf0 : ∀ φ, 0 ≤ f φ) (F : (α → ℂ) → Matrix ι ι ℂ) :
    matInt (μ.withDensity (fun φ => ENNReal.ofReal (f φ))) F = matInt μ (fun φ => ((f φ : ℝ) : ℂ) • F φ) := by
  ext i j
  show ∫ φ, F φ i j ∂(μ.withDensity (fun φ => ENNReal.ofReal (f φ))) = ∫ φ, (((f φ : ℝ) : ℂ) • F φ) i j ∂μ
  have hmeas : Measurable (fun v => Real.toNNReal (f v)) := hf.measurable.real_toNNReal
  have := integral_withDensity_eq_integral_smul hmeas (fun φ => F φ i j) (μ := μ)
  have e : (fun v => ENNReal.ofReal (f v)) = (fun v => ((Real.toNNReal (f v) : NNReal) : ENNReal)) := rfl
  rw [e, this]
  apply integral_congr_ae
  filter_upwards with φ
  simp only [Matrix.smul_apply, smul_eq_mul, NNReal.smul_def, Real.coe_toNNReal _ (hf0 φ)]
  rw [Complex.real_smul]

lemma integrable_density (μ : Measure (α → ℂ)) (f : (α → ℂ) → ℝ)
    (hf : Continuous f) (hf0 : ∀ φ, 0 ≤ f φ) (g : (α → ℂ) → ℂ)
    (hg : Integrable (fun φ => ((f φ : ℝ) : ℂ) * g φ) μ) :
    Integrable g (μ.withDensity (fun φ => ENNReal.ofReal (f φ))) := by
  have hmeas : Measurable (fun v => Real.toNNReal (f v)) := hf.measurable.real_toNNReal
  have e : (fun v => ENNReal.ofReal (f v)) = (fun v => ((Real.toNNReal (f v) : NNReal) : ENNReal)) := rfl
  rw [e, integrable_withDensity_iff_integrable_smul hmeas]
  refine hg.congr (Filter.Eventually.of_forall (fun φ => ?_))
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hf0 φ), Complex.real_smul]

lemma trace_matInt {ι : Type*} [Fintype ι] (μ : Measure (α → ℂ)) (A : (α → ℂ) → Matrix ι ι ℂ)
    (hA : ∀ i j, Integrable (fun φ => A φ i j) μ) :
    (matInt μ A).trace = ∫ φ, (A φ).trace ∂μ := by
  simp only [trace, diag]
  rw [integral_finset_sum _ (fun i _ => hA i i)]
  rfl

end Construction

section Main

theorem thm4_main [Nonempty α] (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ)
    (hΨ : IsUnitVec Ψ) (hsym : IsSymVec Ψ) :
    (∃ (μ : Measure (α → ℂ)) (ω : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ),
        IsPureStateMeasure μ ∧
        (∀ φ, IsUnitVec φ → IsAlmostIID k r (proj φ) (ω φ)) ∧
        MatIntegrable μ ω ∧
        (matInt μ ω -
          ((1 - epsPure (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef) ∧
      epsPure (Fintype.card α) n k r ≤ expBound (Fintype.card α) n k r := by
  refine ⟨?_, eps_bound _ n k r Fintype.card_pos hrk hkn⟩
  set μφ := HaarAux.unifPure (α := α) with hμφ
  have hμ := HaarAux.unifPure_isUniform (α := α)
  haveI := hμ.1
  set D := Fintype.card α with hD
  have hD1 : 1 ≤ D := Fintype.card_pos
  set ε := epsPure D n k r with hε_def
  have hpsdT : ∀ φ : α → ℂ, (tpow k (proj φ)).PosSemidef := fun φ => by rw [tpow_proj_eq]; exact proj_psd _
  have hiT : ∀ i j, Integrable (fun φ => tpow k (proj φ) i j) μφ :=
    fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry (cont_tpow_proj k) i j)
  by_cases hε : 1 ≤ ε
  · refine ⟨μφ, fun φ => tpow k (proj φ), ⟨hμ.1, hμ.2.1⟩, fun φ hφ => tpow_almostIID r hrk φ hφ, hiT, ?_⟩
    have h1 : (matInt μφ (fun φ => tpow k (proj φ))).PosSemidef := matInt_psd μφ _ hpsdT hiT
    have h2 := ptraceLast_proj_psd hkn Ψ
    have e : matInt μφ (fun φ => tpow k (proj φ)) - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) =
        matInt μφ (fun φ => tpow k (proj φ)) + ((ε - 1 : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    exact h1.add (h2.smul (by exact_mod_cast sub_nonneg.mpr hε))
  push Not at hε
  set d : ℝ := (symDim D (n - k) : ℝ) with hd
  have hdpos : 0 < d := by rw [hd]; unfold symDim; exact_mod_cast Nat.choose_pos (by omega)
  have h1ε : 0 < 1 - ε := by linarith
  set c : ℝ := d / (1 - ε) with hc
  have hcpos : 0 < c := div_pos hdpos h1ε
  set P : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ := fun φ => almostProj k r φ with hP
  set X : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ := fun φ => postsel hkn (proj Ψ) φ with hX
  set Z : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ := fun φ => P φ * X φ * P φ with hZ
  set τ : (α → ℂ) → ℝ := fun φ => (Z φ).trace.re with hτ
  have hZpsd : ∀ φ, (Z φ).PosSemidef := fun φ => Z_psd hkn r Ψ φ
  have hτ0 : ∀ φ, 0 ≤ τ φ := fun φ => (psd_trace_re (hZpsd φ)).2
  have hcontP : Continuous P := cont_almostProj k r
  have hcontX : Continuous X := cont_postsel hkn (proj Ψ)
  have hcontZ : Continuous Z := (hcontP.matrix_mul hcontX).matrix_mul hcontP
  have hcontτ : Continuous τ := by
    apply Complex.continuous_re.comp
    simp only [trace, diag]
    exact continuous_finset_sum _ (fun i _ => cont_entry hcontZ i i)
  set hden : (α → ℂ) → ℝ := fun φ => c * τ φ with hhden
  have hden0 : ∀ φ, 0 ≤ hden φ := fun φ => mul_nonneg hcpos.le (hτ0 φ)
  have hcontden : Continuous hden := continuous_const.mul hcontτ
  set μ := μφ.withDensity (fun φ => ENNReal.ofReal (hden φ)) with hμdef
  set ω : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ :=
    fun φ => if τ φ = 0 then tpow k (proj φ) else ((τ φ : ℂ)⁻¹) • Z φ with hω
  have hhω : ∀ φ, ((hden φ : ℝ) : ℂ) • ω φ = (c : ℂ) • Z φ := by
    intro φ
    by_cases h0 : τ φ = 0
    · have hZ0 : Z φ = 0 := psd_zero_of_trace (hZpsd φ) h0
      simp only [hω, if_pos h0, hhden, h0, mul_zero, Complex.ofReal_zero, zero_smul]
      rw [hZ0, smul_zero]
    · simp only [hω, if_neg h0, hhden, smul_smul]
      congr 1
      have : (τ φ : ℂ) ≠ 0 := by exact_mod_cast h0
      push_cast; field_simp
  have hiP : ∀ i j, Integrable (fun φ => P φ i j) μφ := fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry hcontP i j)
  have hiX : ∀ i j, Integrable (fun φ => X φ i j) μφ := fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry hcontX i j)
  have hiPX : ∀ i j, Integrable (fun φ => (P φ * X φ) i j) μφ := fun i j =>
    integrable_of_cont μφ hμ.2.1 _ (cont_entry (hcontP.matrix_mul hcontX) i j)
  have hiXP : ∀ i j, Integrable (fun φ => (X φ * P φ) i j) μφ := fun i j =>
    integrable_of_cont μφ hμ.2.1 _ (cont_entry (hcontX.matrix_mul hcontP) i j)
  have hiZ : ∀ i j, Integrable (fun φ => Z φ i j) μφ := fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry hcontZ i j)
  -- Lemma 2 summed
  obtain ⟨L1, L2⟩ := lemma2_partial n k hkn Ψ hsym μφ hμ (Finset.range (r + 1))
    (fun j hj => by have := Finset.mem_range.mp hj; omega)
  rw [sum_le_r n k r hrk hkn Ψ hΨ hsym μφ hμ] at L1 L2
  have L3 := (L2Aux.lemma2_main n k 0 (Nat.zero_le _) hkn Ψ hsym μφ hμ).2.2
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdC' : ((d : ℝ) : ℂ) = ((symDim D (n - k) : ℕ) : ℂ) := by rw [hd, Complex.ofReal_natCast]
  have hsC : ((symDim D (n - k) : ℕ) : ℂ) ≠ 0 := by rw [← hdC']; exact hdC
  have hPX : matInt μφ (fun φ => P φ * X φ) = ((d : ℂ)⁻¹ * ((1 - ε : ℝ) : ℂ)) • ptraceLast hkn (proj Ψ) := by
    have e : (fun φ => P φ * X φ) = (fun φ => (∑ j ∈ Finset.range (r + 1), defectProj k j φ) * postsel hkn (proj Ψ) φ) := rfl
    rw [hdC', e, ← smul_smul, ← L1, smul_smul, inv_mul_cancel₀ hsC, one_smul]
  have hXP : matInt μφ (fun φ => X φ * P φ) = ((d : ℂ)⁻¹ * ((1 - ε : ℝ) : ℂ)) • ptraceLast hkn (proj Ψ) := by
    have e : (fun φ => X φ * P φ) = (fun φ => postsel hkn (proj Ψ) φ * ∑ j ∈ Finset.range (r + 1), defectProj k j φ) := rfl
    rw [hdC', e, ← smul_smul, ← L2, smul_smul, inv_mul_cancel₀ hsC, one_smul]
  have hXX : matInt μφ X = (d : ℂ)⁻¹ • ptraceLast hkn (proj Ψ) := by
    rw [hdC', ← L3, smul_smul, inv_mul_cancel₀ hsC, one_smul]
  -- Y
  set lam : ℝ := 1 - ε with hlam
  set Y : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ :=
    fun φ => (P φ - (lam : ℂ) • 1) * X φ * (P φ - (lam : ℂ) • 1) with hY
  have hcontY : Continuous Y := by
    have hB : Continuous (fun φ => P φ - (lam : ℂ) • (1 : Matrix (Fin k → α) (Fin k → α) ℂ)) :=
      hcontP.sub continuous_const
    exact (hB.matrix_mul hcontX).matrix_mul hB
  have hiY : ∀ i j, Integrable (fun φ => Y φ i j) μφ := fun i j => integrable_of_cont μφ hμ.2.1 _ (cont_entry hcontY i j)
  have hYpsd : ∀ φ, (Y φ).PosSemidef := by
    intro φ
    have hXpsd : (X φ).PosSemidef := by rw [hX]; simp only; rw [postsel_proj]; exact proj_psd _
    have hBh : (P φ - (lam : ℂ) • (1 : Matrix (Fin k → α) (Fin k → α) ℂ))ᴴ = P φ - (lam : ℂ) • 1 := by
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
      congr 1
      rw [hP]; simp only; rw [P2Aux.almostProj_herm]
    have := hXpsd.mul_mul_conjTranspose_same (P φ - (lam : ℂ) • 1)
    rw [hBh] at this
    exact this
  have hYint := matInt_psd μφ Y hYpsd hiY
  have hYexp : ∀ φ, Y φ = Z φ - (lam : ℂ) • (P φ * X φ) - (lam : ℂ) • (X φ * P φ) +
      ((lam : ℂ) * lam) • X φ := by
    intro φ
    simp only [hY, hZ, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    abel
  have hYm : matInt μφ Y = matInt μφ Z - (lam : ℂ) • matInt μφ (fun φ => P φ * X φ) -
      (lam : ℂ) • matInt μφ (fun φ => X φ * P φ) + ((lam : ℂ) * lam) • matInt μφ X := by
    have e1 : matInt μφ Y = matInt μφ (fun φ => Z φ - (lam : ℂ) • (P φ * X φ) -
        (lam : ℂ) • (X φ * P φ) + ((lam : ℂ) * lam) • X φ) := by
      congr 1; funext φ; exact hYexp φ
    rw [e1, matInt_add, matInt_sub, matInt_sub, matInt_smul, matInt_smul, matInt_smul]
    · exact hiZ
    · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact (hiPX i j).const_mul _
    · intro i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (hiZ i j).sub ((hiPX i j).const_mul _)
    · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact (hiXP i j).const_mul _
    · intro i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact ((hiZ i j).sub ((hiPX i j).const_mul _)).sub ((hiXP i j).const_mul _)
    · intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; exact (hiX i j).const_mul _
  -- matInt μ ω
  have hmat : matInt μ ω = (c : ℂ) • matInt μφ Z := by
    rw [hμdef, matInt_density μφ hden hcontden hden0 ω]
    simp_rw [hhω]
    exact matInt_smul μφ _ _
  -- total mass
  have htrPX : ((matInt μφ (fun φ => P φ * X φ)).trace) = (d : ℂ)⁻¹ * ((1 - ε : ℝ) : ℂ) := by
    rw [hPX, trace_smul, trace_ptraceLast, trace_proj_unit Ψ hΨ, smul_eq_mul, mul_one]
  have hintτ : ∫ φ, τ φ ∂μφ = (1 - ε) / d := by
    have h1 : ∀ᵐ φ ∂μφ, ((τ φ : ℝ) : ℂ) = (P φ * X φ).trace := by
      filter_upwards [hμ.2.1] with φ hφ
      rw [← (psd_trace_re (hZpsd φ)).1]
      simp only [hZ]
      rw [Matrix.trace_mul_cycle, P2Aux.almostProj_sq r φ hφ]
    have h2 : ((∫ φ, τ φ ∂μφ : ℝ) : ℂ) = (matInt μφ (fun φ => P φ * X φ)).trace := by
      rw [← integral_complex_ofReal, integral_congr_ae h1, trace_matInt μφ _ hiPX]
    rw [htrPX] at h2
    have h3 : ((∫ φ, τ φ ∂μφ : ℝ) : ℂ) = (((1 - ε) / d : ℝ) : ℂ) := by rw [h2]; push_cast; ring
    exact_mod_cast h3
  have hτint : Integrable τ μφ := integrable_of_cont_real μφ hμ.2.1 τ hcontτ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hτint.const_mul c) (Filter.Eventually.of_forall hden0)]
    show ENNReal.ofReal (∫ φ, c * τ φ ∂μφ) = 1
    rw [integral_const_mul, hintτ, hc]
    rw [show d / (1 - ε) * ((1 - ε) / d) = 1 by field_simp, ENNReal.ofReal_one]
  have hae : ∀ᵐ v ∂μ, IsUnitVec v := (withDensity_absolutelyContinuous μφ _).ae_le hμ.2.1
  refine ⟨μ, ω, ⟨hprob, hae⟩, ?_, ?_, ?_⟩
  · -- almost iid
    intro φ hφ
    by_cases h0 : τ φ = 0
    · simp only [hω, if_pos h0]; exact tpow_almostIID r hrk φ hφ
    · simp only [hω, if_neg h0]
      have hτpos : 0 < τ φ := lt_of_le_of_ne (hτ0 φ) (Ne.symm h0)
      apply P2Aux.isAlmostIID_of r hrk φ hφ
      · constructor
        · have : ((τ φ : ℂ)⁻¹) = (((τ φ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
          rw [this]
          exact (hZpsd φ).smul (by positivity)
        · rw [trace_smul, (psd_trace_re (hZpsd φ)).1, smul_eq_mul]
          have : (τ φ : ℂ) ≠ 0 := by exact_mod_cast h0
          simp only [hτ] at this ⊢
          exact inv_mul_cancel₀ this
      · intro π
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        simp only [hZ, hP, hX]
        rw [conj_mul3, P2Aux.almostProj_perm, X_perm hkn Ψ hsym φ π]
      · rw [Matrix.mul_smul]
        congr 1
        simp only [hZ, hP]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, P2Aux.almostProj_sq r φ hφ]
  · -- integrability
    intro i j
    apply integrable_density μφ hden hcontden hden0
    have : (fun φ => ((hden φ : ℝ) : ℂ) * ω φ i j) = fun φ => (c : ℂ) * Z φ i j := by
      funext φ
      have := congrFun (congrFun (hhω φ) i) j
      simpa only [Matrix.smul_apply, smul_eq_mul] using this
    rw [this]
    exact (hiZ i j).const_mul _
  · -- the inequality
    have hfinal : matInt μ ω - ((1 - ε : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) = (c : ℂ) • matInt μφ Y := by
      rw [hmat, hYm, hPX, hXP, hXX]
      have h1εC : ((1 - ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1ε.ne'
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hlam, hc]
      push_cast
      field_simp
      ring
    rw [hfinal]
    exact hYint.smul (by exact_mod_cast hcpos.le)

end Main

end T4Aux


namespace SchAux

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma trace_cfc_herm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : ℝ → ℝ) :
    (cfc h H).trace = ∑ i, ((h (hH.eigenvalues i) : ℝ) : ℂ) := by
  rw [hH.cfc_eq h]
  unfold IsHermitian.cfc
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose]
  have hU : (star (hH.eigenvectorUnitary : Matrix ι ι ℂ)) * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.star_mul_self_of_mem (hH.eigenvectorUnitary).2
  rw [← Matrix.star_eq_conjTranspose, hU, Matrix.one_mul, trace_diagonal]
  rfl

lemma schatten_herm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (p : ENNReal) (hp : p ≠ ⊤) (hp0 : 0 < p.toReal) :
    WHMultiplicativity.schattenNorm p H = (∑ i, |hH.eigenvalues i| ^ p.toReal) ^ (1 / p.toReal) := by
  unfold WHMultiplicativity.schattenNorm
  rw [if_neg hp]
  congr 1
  have hHH : Hᴴ * H = cfc (fun x : ℝ => x ^ 2) H := by
    rw [cfc_pow_id H 2 hH.isSelfAdjoint, hH.eq, sq]
  rw [hHH]
  rw [← cfc_comp (g := fun x : ℝ => x ^ (p.toReal / 2)) (f := fun x : ℝ => x ^ 2) (a := H)
    (ha := hH.isSelfAdjoint)
    (hg := (Real.continuous_rpow_const (by positivity)).continuousOn) (hf := (continuous_pow 2).continuousOn)]
  rw [trace_cfc_herm hH]
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Complex.ofReal_re]
  simp only [Function.comp]
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1; push_cast; ring

lemma opnorm_bound {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ) (hc : 0 ≤ c)
    (hl : ∀ i, |hH.eigenvalues i| ≤ c) : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  set b := hH.eigenvectorBasis with hb
  have key : ∀ i, inner ℂ (b i) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H x) =
      ((hH.eigenvalues i : ℝ) : ℂ) * inner ℂ (b i) x := by
    intro i
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      ofLp_toEuclideanCLM]
    have hv := hH.mulVec_eigenvectorBasis i
    have h1 : WithLp.ofLp (b i) = ⇑(b i) := rfl
    rw [h1, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
    have h2 : star ⇑(b i) ᵥ* H = star (H *ᵥ ⇑(b i)) := by
      rw [Matrix.star_mulVec, hH.eq]
    rw [h2, hv]
    simp only [star_smul, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm]
    simp [Complex.real_smul]
    left; rw [hb]; exact dotProduct_comm _ _
  have h1 := b.sum_sq_norm_inner_right (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H x)
  have h2 := b.sum_sq_norm_inner_right x
  have h3 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H x‖ ^ 2 ≤ (c * ‖x‖) ^ 2 := by
    rw [← h1, mul_pow, ← h2, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [key, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := hl i
    nlinarith [abs_nonneg (hH.eigenvalues i)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h3

lemma onb_trace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (A : Matrix ι ι ℂ) :
    ∑ i, star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)) = A.trace := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem (hH.eigenvectorUnitary).2
  have hb : ∀ i a, (hH.eigenvectorBasis i) a = U a i := fun i a => by
    rw [hU, IsHermitian.eigenvectorUnitary_apply]
  have : ∑ i, star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis i)) = (star U * A * U).trace := by
    simp only [trace, diag, mul_apply, dotProduct, mulVec, Pi.star_apply, star_apply]
    apply Finset.sum_congr rfl; intro i _
    simp_rw [hb, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro c _
    ring
  rw [this, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hUU, Matrix.mul_one]

lemma psd_quad {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧ (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 v
  rw [Complex.nonneg_iff] at h
  exact ⟨h.1, h.2.symm⟩

lemma key_bounds {ρ Y : Matrix ι ι ℂ} (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (hY : Y.PosSemidef ∧ Y.trace = 1)
    (lam : ℝ) (hYl : (Y - (lam : ℂ) • ρ).PosSemidef) (hH : (ρ - Y).IsHermitian) :
    (∀ i, |hH.eigenvalues i| ≤ 1 - lam) ∧ ∑ i, |hH.eigenvalues i| ≤ 2 * (1 - lam) := by
  set b := hH.eigenvectorBasis with hb
  set a : ι → ℝ := fun i => (star ⇑(b i) ⬝ᵥ (ρ *ᵥ ⇑(b i))).re with ha
  set c : ι → ℝ := fun i => (star ⇑(b i) ⬝ᵥ ((Y - (lam : ℂ) • ρ) *ᵥ ⇑(b i))).re with hc
  have ha0 : ∀ i, 0 ≤ a i := fun i => (psd_quad hρ.1 _).1
  have hc0 : ∀ i, 0 ≤ c i := fun i => (psd_quad hYl _).1
  have hsa : ∑ i, a i = 1 := by
    have := onb_trace hH ρ
    rw [hρ.2] at this
    have h2 := congrArg Complex.re this
    rw [Complex.re_sum] at h2
    simpa [ha] using h2
  have hsc : ∑ i, c i = 1 - lam := by
    have h2 := congrArg Complex.re (onb_trace hH (Y - (lam : ℂ) • ρ))
    rw [Complex.re_sum, trace_sub, trace_smul, hρ.2, hY.2] at h2
    simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h2
    exact h2
  have hlam : 0 ≤ 1 - lam := by rw [← hsc]; exact Finset.sum_nonneg (fun i _ => hc0 i)
  have hlv : ∀ i, hH.eigenvalues i = (1 - lam) * a i - c i := by
    intro i
    rw [hH.eigenvalues_eq i]
    have e : ρ - Y = ((1 - lam : ℝ) : ℂ) • ρ - (Y - (lam : ℂ) • ρ) := by
      ext x y; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    have e2 : ∀ v, (ρ - Y) *ᵥ v = ((1 - lam : ℝ) : ℂ) • (ρ *ᵥ v) - ((Y - (lam : ℂ) • ρ) *ᵥ v) := by
      intro v; rw [e, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [e2, dotProduct_sub, dotProduct_smul]
    simp only [RCLike.re_to_complex, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, ha, hc, hb]
  have hai : ∀ i, a i ≤ 1 := fun i => by
    rw [← hsa]; exact Finset.single_le_sum (f := a) (fun j _ => ha0 j) (Finset.mem_univ i)
  have hci : ∀ i, c i ≤ 1 - lam := fun i => by
    rw [← hsc]; exact Finset.single_le_sum (f := c) (fun j _ => hc0 j) (Finset.mem_univ i)
  have habs : ∀ i, |hH.eigenvalues i| ≤ (1 - lam) * a i + c i := by
    intro i; rw [hlv i, abs_le]; constructor <;> nlinarith [ha0 i, hc0 i, mul_nonneg hlam (ha0 i)]
  constructor
  · intro i
    rw [hlv i, abs_le]
    constructor
    · nlinarith [hci i, mul_nonneg hlam (ha0 i)]
    · nlinarith [mul_le_mul_of_nonneg_left (hai i) hlam, hc0 i]
  · calc ∑ i, |hH.eigenvalues i| ≤ ∑ i, ((1 - lam) * a i + c i) := Finset.sum_le_sum (fun i _ => habs i)
      _ = (1 - lam) * ∑ i, a i + ∑ i, c i := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (1 - lam) := by rw [hsa, hsc]; ring

lemma schatten_concl {ρ Y : Matrix ι ι ℂ} (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (hY : Y.PosSemidef ∧ Y.trace = 1)
    (lam : ℝ) (hYl : (Y - (lam : ℂ) • ρ).PosSemidef) (p : ENNReal) (hp : 1 ≤ p) :
    WHMultiplicativity.schattenNorm p (ρ - Y) ≤ (2 : ℝ) ^ (1 / p).toReal * (1 - lam) := by
  have hH : (ρ - Y).IsHermitian := hρ.1.isHermitian.sub hY.1.isHermitian
  obtain ⟨hb1, hb2⟩ := key_bounds hρ hY lam hYl hH
  have hlam : 0 ≤ 1 - lam := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (hH.eigenvalues i)); linarith
  by_cases htop : p = ⊤
  · subst htop
    unfold WHMultiplicativity.schattenNorm
    rw [if_pos rfl]
    simp only [ENNReal.div_top, ENNReal.toReal_zero, Real.rpow_zero, one_mul]
    exact opnorm_bound hH (1 - lam) hlam hb1
  · have hq1 : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono htop hp
      simpa using this
    have hq0 : 0 < p.toReal := by linarith
    rw [schatten_herm hH p htop hq0]
    have hdiv : (1 / p).toReal = 1 / p.toReal := by
      rw [ENNReal.toReal_div, ENNReal.toReal_one]
    rw [hdiv]
    have hsum : ∑ i, |hH.eigenvalues i| ^ p.toReal ≤ 2 * (1 - lam) ^ p.toReal := by
      have h1 : ∀ i, |hH.eigenvalues i| ^ p.toReal ≤ |hH.eigenvalues i| * (1 - lam) ^ (p.toReal - 1) := by
        intro i
        have e : |hH.eigenvalues i| ^ p.toReal = |hH.eigenvalues i| * |hH.eigenvalues i| ^ (p.toReal - 1) := by
          rw [← Real.rpow_one_add' (abs_nonneg _) (by linarith)]; congr 1; ring
        rw [e]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact Real.rpow_le_rpow (abs_nonneg _) (hb1 i) (by linarith)
      calc ∑ i, |hH.eigenvalues i| ^ p.toReal ≤ ∑ i, |hH.eigenvalues i| * (1 - lam) ^ (p.toReal - 1) :=
            Finset.sum_le_sum (fun i _ => h1 i)
        _ = (∑ i, |hH.eigenvalues i|) * (1 - lam) ^ (p.toReal - 1) := by rw [Finset.sum_mul]
        _ ≤ (2 * (1 - lam)) * (1 - lam) ^ (p.toReal - 1) :=
            mul_le_mul_of_nonneg_right hb2 (by positivity)
        _ = 2 * (1 - lam) ^ p.toReal := by
            rw [mul_assoc, ← Real.rpow_one_add' hlam (by linarith)]
            · congr 2; ring
    calc (∑ i, |hH.eigenvalues i| ^ p.toReal) ^ (1 / p.toReal) ≤ (2 * (1 - lam) ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ => by positivity)) hsum (by positivity)
      _ = (2 : ℝ) ^ (1 / p.toReal) * (1 - lam) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hlam, mul_one_div_cancel hq0.ne',
            Real.rpow_one]

lemma trace_norm_smul_state {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (c : ℝ) :
    WHMultiplicativity.schattenNorm 1 ((c : ℂ) • ρ) = |c| := by
  have hH : ((c : ℂ) • ρ).IsHermitian := by
    have := hρ.1.isHermitian
    unfold IsHermitian at this ⊢
    rw [conjTranspose_smul, this, Complex.star_def, Complex.conj_ofReal]
  rw [schatten_herm hH 1 ENNReal.one_ne_top (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  have hlv : ∀ i, hH.eigenvalues i = c * (star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (ρ *ᵥ ⇑(hH.eigenvectorBasis i))).re := by
    intro i
    rw [hH.eigenvalues_eq i, Matrix.smul_mulVec, dotProduct_smul]
    simp [Complex.re_ofReal_mul]
  simp_rw [hlv, abs_mul]
  rw [← Finset.mul_sum]
  have h0 : ∀ i, |(star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (ρ *ᵥ ⇑(hH.eigenvectorBasis i))).re| =
      (star ⇑(hH.eigenvectorBasis i) ⬝ᵥ (ρ *ᵥ ⇑(hH.eigenvectorBasis i))).re := fun i =>
    abs_of_nonneg (psd_quad hρ.1 _).1
  simp_rw [h0]
  have h2 := congrArg Complex.re (onb_trace hH ρ)
  rw [Complex.re_sum, hρ.2, Complex.one_re] at h2
  rw [h2, mul_one]

lemma msqrt_smul {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (c : ℝ) (hc : 0 ≤ c) :
    DeFinettiAnyDist.msqrt ((c : ℂ) • ρ) = ((Real.sqrt c : ℝ) : ℂ) • DeFinettiAnyDist.msqrt ρ := by
  unfold DeFinettiAnyDist.msqrt
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  have e1 : ((c : ℂ) • ρ) = c • ρ := by rw [Complex.coe_smul]
  rw [e1, ← cfc_comp_smul c Real.sqrt ρ (hf := Real.continuous_sqrt.continuousOn) (ha := hsa)]
  have e2 : (fun x : ℝ => Real.sqrt (c • x)) = fun x => Real.sqrt c * Real.sqrt x := by
    funext x; rw [smul_eq_mul, Real.sqrt_mul hc]
  rw [e2, cfc_const_mul (Real.sqrt c) Real.sqrt ρ (hf := Real.continuous_sqrt.continuousOn)]
  rw [Complex.coe_smul]

lemma msqrt_mul_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    DeFinettiAnyDist.msqrt ρ * DeFinettiAnyDist.msqrt ρ = ρ := by
  unfold DeFinettiAnyDist.msqrt
  have h0 : 0 ≤ ρ := Matrix.nonneg_iff_posSemidef.mpr hρ
  have e : cfc Real.sqrt ρ = CFC.sqrt ρ := by
    rw [CFC.sqrt_eq_real_sqrt ρ h0, cfcₙ_eq_cfc (hf := Real.continuous_sqrt.continuousOn) (hf0 := Real.sqrt_zero)]
  rw [e]
  exact CFC.sqrt_mul_sqrt_self ρ h0

lemma trace_mul_psd {M A : Matrix ι ι ℂ} (hM : M.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (M * A).trace.re := by
  have h0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  set S := CFC.sqrt A with hSdef
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A h0
  have hSh : Sᴴ = S := by
    have : IsSelfAdjoint S := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)
    exact this
  rw [← hSS, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  have e : S * (M * S) = S * M * Sᴴ := by rw [hSh, Matrix.mul_assoc]
  rw [e]
  have := (hM.mul_mul_conjTranspose_same S).trace_nonneg
  rw [Complex.nonneg_iff] at this
  exact this.1

lemma psd_trace_re' {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ A.trace.re := by
  have h := hA.trace_nonneg
  rw [Complex.nonneg_iff] at h
  exact h.1

open DeFinettiAnyDist in
lemma Dmax_le {ρ' Y : Matrix ι ι ℂ} (t : ℝ) (ht : 0 < t) (h : ((t : ℂ) • Y - ρ').PosSemidef) :
    Dmax ρ' Y ≤ ((Real.log t : ℝ) : EReal) := by
  unfold Dmax
  rw [← ENNReal.log_ofReal_of_pos ht]
  apply ENNReal.log_le_log
  exact iInf₂_le t ⟨ht.le, h⟩

lemma smul_psd {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (c : ℝ) (hc : 0 ≤ c) : ((c : ℂ) • A).PosSemidef :=
  hA.smul (by exact_mod_cast hc)

open DeFinettiAnyDist in
lemma item3 {ρ Y : Matrix ι ι ℂ} (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (hY : Y.PosSemidef ∧ Y.trace = 1)
    (lam : ℝ) (hYl : (Y - (lam : ℂ) • ρ).PosSemidef) (hlam : 0 < lam) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    DmaxSmoothTD ε ρ Y ≤ ((-Real.log lam + Real.log (1 - ε) : ℝ) : EReal) ∧
    DmaxSmoothPD ε ρ Y ≤ ((-Real.log lam + Real.log (1 - ε ^ 2) : ℝ) : EReal) ∧
    DH ε ρ Y ≤ ((-Real.log lam - Real.log (1 - ε) : ℝ) : EReal) := by
  have h1ε : 0 < 1 - ε := by linarith
  have h1ε2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hscale : ∀ s : ℝ, 0 < s → ((s / lam : ℝ) : ℂ) • Y - ((s : ℝ) : ℂ) • ρ = ((s / lam : ℝ) : ℂ) • (Y - (lam : ℂ) • ρ) := by
    intro s hs
    rw [smul_sub, smul_smul]
    congr 2
    push_cast; field_simp
  refine ⟨?_, ?_, ?_⟩
  · -- trace distance smoothing
    set ρ' : Matrix ι ι ℂ := ((1 - ε : ℝ) : ℂ) • ρ with hρ'
    have hsub : IsSubnormalized ρ' := by
      refine ⟨smul_psd hρ.1 _ h1ε.le, ?_⟩
      rw [hρ', trace_smul, hρ.2, smul_eq_mul, mul_one, Complex.ofReal_re]; linarith
    have hdist : genTraceDist ρ' ρ ≤ ε := by
      unfold genTraceDist
      have e : ρ' - ρ = ((-ε : ℝ) : ℂ) • ρ := by
        rw [hρ']; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [e, trace_norm_smul_state hρ, hρ', trace_smul, hρ.2]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_re, Complex.one_re, abs_neg, abs_of_nonneg hε0]
      rw [show (1 - ε - 1) = -ε by ring, abs_neg, abs_of_nonneg hε0]; linarith
    calc DmaxSmoothTD ε ρ Y ≤ Dmax ρ' Y := iInf₂_le ρ' ⟨hsub, hdist⟩
      _ ≤ ((Real.log ((1 - ε) / lam) : ℝ) : EReal) := by
          apply Dmax_le _ (div_pos h1ε hlam)
          rw [hρ', hscale _ h1ε]
          exact smul_psd hYl _ (div_pos h1ε hlam).le
      _ = _ := by
          rw [Real.log_div h1ε.ne' hlam.ne']; congr 1; ring
  · -- purified distance smoothing
    set ρ' : Matrix ι ι ℂ := ((1 - ε ^ 2 : ℝ) : ℂ) • ρ with hρ'
    have hsub : IsSubnormalized ρ' := by
      refine ⟨smul_psd hρ.1 _ h1ε2.le, ?_⟩
      rw [hρ', trace_smul, hρ.2, smul_eq_mul, mul_one, Complex.ofReal_re]; nlinarith
    have hdist : purifiedDist ρ' ρ ≤ ε := by
      unfold purifiedDist genFid
      rw [hρ', msqrt_smul hρ.1 _ h1ε2.le, Matrix.smul_mul, msqrt_mul_self hρ.1, trace_norm_smul_state hρ,
        trace_smul, hρ.2]
      simp only [smul_eq_mul, mul_one, Complex.ofReal_re, Complex.one_re, sub_self, mul_zero, Real.sqrt_zero,
        add_zero]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1ε2.le, show 1 - (1 - ε ^ 2) = ε ^ 2 by ring,
        Real.sqrt_sq hε0]
    calc DmaxSmoothPD ε ρ Y ≤ Dmax ρ' Y := iInf₂_le ρ' ⟨hsub, hdist⟩
      _ ≤ ((Real.log ((1 - ε ^ 2) / lam) : ℝ) : EReal) := by
          apply Dmax_le _ (div_pos h1ε2 hlam)
          rw [hρ', hscale _ h1ε2]
          exact smul_psd hYl _ (div_pos h1ε2 hlam).le
      _ = _ := by
          rw [Real.log_div h1ε2.ne' hlam.ne']; congr 1; ring
  · -- hypothesis testing
    unfold DH
    have hpos : 0 < lam * (1 - ε) := mul_pos hlam h1ε
    have hinf : ENNReal.ofReal (lam * (1 - ε)) ≤ ⨅ (M : Matrix ι ι ℂ)
        (_ : M.PosSemidef ∧ ((1 : Matrix ι ι ℂ) - M).PosSemidef ∧ 1 - ε ≤ (M * ρ).trace.re),
        ENNReal.ofReal (M * Y).trace.re := by
      apply le_iInf₂
      intro M hM
      apply ENNReal.ofReal_le_ofReal
      have h1 := trace_mul_psd hM.1 hYl
      rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, Complex.sub_re, smul_eq_mul,
        Complex.re_ofReal_mul] at h1
      nlinarith [hM.2.2]
    have hlog := ENNReal.log_le_log hinf
    rw [ENNReal.log_ofReal_of_pos hpos] at hlog
    have := EReal.neg_le_neg_iff.mpr hlog
    calc -ENNReal.log _ ≤ -((Real.log (lam * (1 - ε)) : ℝ) : EReal) := this
      _ = _ := by
          rw [Real.log_mul hlam.ne' h1ε.ne', ← EReal.coe_neg]; congr 1; ring

lemma unit_entry_le (U : Matrix.unitaryGroup ι ℂ) (i j : ι) : ‖(U : Matrix ι ι ℂ) i j‖ ≤ 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) j) j
  simp only [mul_apply, star_apply, one_apply_eq] at h
  have h2 : ∑ x, ‖(U : Matrix ι ι ℂ) x j‖ ^ 2 = 1 := by
    have : ∀ x, star ((U : Matrix ι ι ℂ) x j) * (U : Matrix ι ι ℂ) x j = ((‖(U : Matrix ι ι ℂ) x j‖ ^ 2 : ℝ) : ℂ) := by
      intro x; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [this] at h
    exact_mod_cast h
  have h3 : ‖(U : Matrix ι ι ℂ) i j‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => ‖(U : Matrix ι ι ℂ) x j‖ ^ 2) (fun x _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((U : Matrix ι ι ℂ) i j)]

lemma state_entry_le {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (i j : ι) : ‖ρ i j‖ ≤ 1 := by
  have hH := hρ.1.isHermitian
  have hsp := hH.spectral_theorem
  set U := hH.eigenvectorUnitary
  have e : ρ i j = ∑ l, (U : Matrix ι ι ℂ) i l * ((hH.eigenvalues l : ℝ) : ℂ) * star ((U : Matrix ι ι ℂ) j l) := by
    conv_lhs => rw [hsp]
    rw [Unitary.conjStarAlgAut_apply]
    simp only [mul_apply, diagonal_apply, Function.comp, star_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ite_mul, zero_mul]
    rfl
  rw [e]
  have hsum : ∑ l, hH.eigenvalues l = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this
    have h2 := congrArg Complex.re this
    simp only [Complex.one_re, Complex.re_sum, RCLike.ofReal_re] at h2
    exact h2.symm
  calc ‖∑ l, (U : Matrix ι ι ℂ) i l * ((hH.eigenvalues l : ℝ) : ℂ) * star ((U : Matrix ι ι ℂ) j l)‖
      ≤ ∑ l, ‖(U : Matrix ι ι ℂ) i l * ((hH.eigenvalues l : ℝ) : ℂ) * star ((U : Matrix ι ι ℂ) j l)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ l, hH.eigenvalues l := by
        apply Finset.sum_le_sum; intro l _
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hρ.1.eigenvalues_nonneg l)]
        have h1 := unit_entry_le U i l
        have h2 := unit_entry_le U j l
        have h3 := hρ.1.eigenvalues_nonneg l
        calc ‖(U : Matrix ι ι ℂ) i l‖ * hH.eigenvalues l * ‖(U : Matrix ι ι ℂ) j l‖ ≤ 1 * hH.eigenvalues l * 1 := by
              gcongr
          _ = hH.eigenvalues l := by ring
    _ = 1 := hsum

section Nrm

variable (nrm : Matrix ι ι ℂ → ℝ) (tri : ∀ X Z, nrm (X + Z) ≤ nrm X + nrm Z)
  (hom : ∀ (c : ℝ) X, nrm ((c : ℂ) • X) = |c| * nrm X)
include tri hom

lemma nrm_zero : nrm 0 = 0 := by
  have := hom 0 0
  simpa using this

lemma nrm_nonneg (X : Matrix ι ι ℂ) : 0 ≤ nrm X := by
  have h1 := tri X (((-1 : ℝ) : ℂ) • X)
  have e : X + ((-1 : ℝ) : ℂ) • X = 0 := by simp
  rw [e, nrm_zero nrm tri hom, hom] at h1
  simp at h1; linarith

lemma nrm_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) : nrm (∑ x ∈ s, f x) ≤ ∑ x ∈ s, nrm (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm_zero nrm tri hom]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (tri _ _).trans (by linarith)

def Emat (i j : ι) : Matrix ι ι ℂ := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

lemma nrm_le_entries (X : Matrix ι ι ℂ) :
    nrm X ≤ ∑ i, ∑ j, (|(X i j).re| * nrm (Emat i j) + |(X i j).im| * nrm (Complex.I • Emat i j)) := by
  have e : X = ∑ i, ∑ j, ((((X i j).re : ℝ) : ℂ) • Emat i j + (((X i j).im : ℝ) : ℂ) • (Complex.I • Emat i j)) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Emat, Matrix.of_apply, smul_eq_mul]
    have : ∀ i j : ι, (((X i j).re : ℂ) * (if a = i ∧ b = j then 1 else 0) +
        ((X i j).im : ℂ) * (Complex.I * (if a = i ∧ b = j then 1 else 0))) =
        if a = i ∧ b = j then ((X i j).re : ℂ) + (X i j).im * Complex.I else 0 := by
      intro i j; split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Complex.re_add_im]
      · intro j _ hj; rw [if_neg]; tauto
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hi
      apply Finset.sum_eq_zero; intro j _; rw [if_neg]; tauto
    · intro h; exact absurd (Finset.mem_univ a) h
  conv_lhs => rw [e]
  refine (nrm_sum nrm tri hom _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  refine (nrm_sum nrm tri hom _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  refine (tri _ _).trans ?_
  rw [hom, hom]

lemma nrm_bdd : ∃ B, ∀ ρ σ : Matrix ι ι ℂ, (ρ.PosSemidef ∧ ρ.trace = 1) → (σ.PosSemidef ∧ σ.trace = 1) →
    nrm (ρ - σ) ≤ B := by
  refine ⟨∑ i, ∑ j, (2 * nrm (Emat i j) + 2 * nrm (Complex.I • Emat i j)), fun ρ σ hρ hσ => ?_⟩
  refine (nrm_le_entries nrm tri hom _).trans (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_)))
  have hb : ‖(ρ - σ) i j‖ ≤ 2 := by
    rw [Matrix.sub_apply]
    calc ‖ρ i j - σ i j‖ ≤ ‖ρ i j‖ + ‖σ i j‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (state_entry_le hρ i j) (state_entry_le hσ i j)
      _ = 2 := by norm_num
  have h1 : |((ρ - σ) i j).re| ≤ 2 := (Complex.abs_re_le_norm _).trans hb
  have h2 : |((ρ - σ) i j).im| ≤ 2 := (Complex.abs_im_le_norm _).trans hb
  have n1 := nrm_nonneg nrm tri hom (Emat i j)
  have n2 := nrm_nonneg nrm tri hom (Complex.I • Emat i j)
  nlinarith [mul_le_mul_of_nonneg_right h1 n1, mul_le_mul_of_nonneg_right h2 n2]

end Nrm

open DeFinettiAnyDist in
lemma item1_nrm {ρ Y : Matrix ι ι ℂ} (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (hY : Y.PosSemidef ∧ Y.trace = 1)
    (lam : ℝ) (hYl : (Y - (lam : ℂ) • ρ).PosSemidef)
    (nrm : Matrix ι ι ℂ → ℝ) (tri : ∀ X Z, nrm (X + Z) ≤ nrm X + nrm Z)
    (hom : ∀ (c : ℝ) X, nrm ((c : ℂ) • X) = |c| * nrm X) :
    nrm (ρ - Y) ≤ (1 - lam) * ⨆ (ρ' : State ι) (σ' : State ι), nrm (ρ'.1 - σ'.1) := by
  have htr : (Y - (lam : ℂ) • ρ).trace = ((1 - lam : ℝ) : ℂ) := by
    rw [trace_sub, trace_smul, hρ.2, hY.2, smul_eq_mul, mul_one]; push_cast; ring
  have hlam : 0 ≤ 1 - lam := by
    have := (psd_trace_re' hYl)
    rw [htr, Complex.ofReal_re] at this; exact this
  obtain ⟨B, hB⟩ := nrm_bdd nrm tri hom
  have hbdd1 : ∀ ρ' : State ι, BddAbove (Set.range fun σ' : State ι => nrm (ρ'.1 - σ'.1)) :=
    fun ρ' => ⟨B, by rintro _ ⟨σ', rfl⟩; exact hB _ _ ρ'.2 σ'.2⟩
  have hbdd2 : BddAbove (Set.range fun ρ' : State ι => ⨆ σ' : State ι, nrm (ρ'.1 - σ'.1)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨ρ', rfl⟩
    haveI : Nonempty (State ι) := ⟨ρ'⟩
    exact ciSup_le (fun σ' => hB _ _ ρ'.2 σ'.2)
  rcases eq_or_lt_of_le hlam with h0 | hpos
  · -- lam = 1
    have hz : Y - (lam : ℂ) • ρ = 0 := by
      apply (hYl.trace_eq_zero_iff).mp
      rw [htr, ← h0, Complex.ofReal_zero]
    have hlam1 : lam = 1 := by linarith
    have : ρ - Y = 0 := by
      rw [hlam1, Complex.ofReal_one, one_smul] at hz
      rw [← neg_sub, hz, neg_zero]
    rw [this, nrm_zero nrm tri hom, ← h0, zero_mul]
  · set σ' : Matrix ι ι ℂ := (((1 - lam)⁻¹ : ℝ) : ℂ) • (Y - (lam : ℂ) • ρ) with hσ'
    have hσst : σ'.PosSemidef ∧ σ'.trace = 1 := by
      refine ⟨hYl.smul (by exact_mod_cast (inv_pos.mpr hpos).le), ?_⟩
      rw [hσ', trace_smul, htr, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    have e : ρ - Y = ((1 - lam : ℝ) : ℂ) • (ρ - σ') := by
      rw [hσ', smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e, hom, abs_of_nonneg hlam]
    apply mul_le_mul_of_nonneg_left _ hlam
    have hstep : nrm (ρ - σ') ≤ ⨆ σ'' : State ι, nrm ((⟨ρ, hρ⟩ : State ι).1 - σ''.1) :=
      le_ciSup_of_le (hbdd1 ⟨ρ, hρ⟩) ⟨σ', hσst⟩ le_rfl
    exact hstep.trans (le_ciSup_of_le hbdd2 ⟨ρ, hρ⟩ le_rfl)

open DeFinettiAnyDist in
theorem conclusions {ρ Y : Matrix ι ι ℂ} (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (hY : Y.PosSemidef ∧ Y.trace = 1)
    (lam : ℝ) (hYl : (Y - (lam : ℂ) • ρ).PosSemidef) :
      (∀ (dist : Matrix ι ι ℂ → Matrix ι ι ℂ → EReal) (f : ℝ → EReal),
          (∀ (ρ σ : Matrix ι ι ℂ) (l : ℝ), IsState ρ → IsState σ →
            (σ - (l : ℂ) • ρ).PosSemidef → dist ρ σ ≤ f l) →
          dist ρ Y ≤ f lam) ∧
      (∀ nrm : Matrix ι ι ℂ → ℝ,
          (∀ X Z, nrm (X + Z) ≤ nrm X + nrm Z) → (∀ (c : ℝ) X, nrm ((c : ℂ) • X) = |c| * nrm X) →
          nrm (ρ - Y) ≤ (1 - lam) * ⨆ (ρ' : State ι) (σ : State ι), nrm (ρ'.1 - σ.1)) ∧
      (∀ p : ENNReal, 1 ≤ p →
          WHMultiplicativity.schattenNorm p (ρ - Y) ≤ (2 : ℝ) ^ (1 / p).toReal * (1 - lam)) ∧
      (0 < lam →
        ∀ Dv : Matrix ι ι ℂ → Matrix ι ι ℂ → EReal,
          (∀ ρ σ₁ σ₂, IsState ρ → σ₁.PosSemidef → (σ₂ - σ₁).PosSemidef → Dv ρ σ₂ ≤ Dv ρ σ₁) →
          (∀ ρ (l : ℝ), IsState ρ → 0 < l → Dv ρ ((l : ℂ) • ρ) = ((-Real.log l : ℝ) : EReal)) →
          Dv ρ Y ≤ ((-Real.log lam : ℝ) : EReal)) ∧
      (0 < lam → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
          DmaxSmoothTD ε ρ Y ≤ ((-Real.log lam + Real.log (1 - ε) : ℝ) : EReal) ∧
          DmaxSmoothPD ε ρ Y ≤ ((-Real.log lam + Real.log (1 - ε ^ 2) : ℝ) : EReal) ∧
          DH ε ρ Y ≤ ((-Real.log lam - Real.log (1 - ε) : ℝ) : EReal)) := by
  refine ⟨fun dist f hf => hf ρ Y lam hρ hY hYl, fun nrm tri hom => item1_nrm hρ hY lam hYl nrm tri hom,
    fun p hp => schatten_concl hρ hY lam hYl p hp, ?_, fun hlam ε h0 h1 => item3 hρ hY lam hYl hlam ε h0 h1⟩
  intro hlam Dv hanti hscale
  have h1 : Dv ρ Y ≤ Dv ρ ((lam : ℂ) • ρ) := hanti ρ ((lam : ℂ) • ρ) Y hρ (smul_psd hρ.1 lam hlam.le) hYl
  rw [hscale ρ lam hρ hlam] at h1
  exact h1

end SchAux

namespace C2Aux

open L1Aux L2Aux C1Aux T4Aux

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma trace_ptraceSitesR' {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}
    (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) : (ptraceSitesR M).trace = M.trace := by
  unfold ptraceSitesR
  have : (reindex (regroup a b k) (regroup a b k) M).trace = M.trace := by
    simp only [trace, diag, reindex_apply, submatrix_apply]
    exact Equiv.sum_comp (regroup a b k).symm (fun p => M p p)
  rw [← this]
  simp only [trace, diag, ptraceR, Matrix.of_apply, Fintype.sum_prod_type]

lemma ptraceSitesR_psd {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {k : ℕ}
    (M : Matrix (Fin k → a × b) (Fin k → a × b) ℂ) (hM : M.PosSemidef) : (ptraceSitesR M).PosSemidef := by
  have : ptraceSitesR M = ∑ x : Fin k → b, M.submatrix (fun i => (regroup a b k).symm (i, x))
      (fun i => (regroup a b k).symm (i, x)) := by
    ext i j
    rw [P2Aux.ptraceSitesR_apply, Matrix.sum_apply]
    rfl
  rw [this]
  exact Matrix.posSemidef_sum _ (fun x _ => hM.submatrix _)

lemma almostIID_state {k r : ℕ} (σ : Matrix α α ℂ) (ρ : Matrix (Fin k → α) (Fin k → α) ℂ)
    (h : IsAlmostIID k r σ ρ) : ρ.PosSemidef ∧ ρ.trace = 1 := by
  obtain ⟨e, φ, ρext, _, _, hst, hpt, _, _⟩ := h
  rw [← hpt]
  exact ⟨ptraceSitesR_psd ρext hst.1, by rw [trace_ptraceSitesR']; exact hst.2⟩

lemma matInt_psd_ae {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : Measure (α → ℂ)) (A : (α → ℂ) → Matrix ι ι ℂ)
    (hA : ∀ᵐ φ ∂μ, (A φ).PosSemidef) (hint : ∀ i j, Integrable (fun φ => A φ i j) μ) :
    (matInt μ A).PosSemidef := by
  classical
  set A' : (α → ℂ) → Matrix ι ι ℂ := fun φ => if (A φ).PosSemidef then A φ else 0 with hA'
  have hae : ∀ i j, (fun φ => A' φ i j) =ᵐ[μ] (fun φ => A φ i j) := by
    intro i j
    filter_upwards [hA] with φ hφ
    simp only [hA', if_pos hφ]
  have heq : matInt μ A = matInt μ A' := by
    ext i j
    exact (integral_congr_ae (hae i j)).symm
  rw [heq]
  apply matInt_psd μ A'
  · intro φ
    by_cases h : (A φ).PosSemidef
    · simp only [hA', if_pos h]; exact h
    · simp only [hA', if_neg h]; exact Matrix.PosSemidef.zero
  · intro i j
    exact (hint i j).congr (hae i j).symm

lemma trace_matInt_one {ι : Type*} [Fintype ι] (μ : Measure (α → ℂ)) [IsProbabilityMeasure μ]
    (A : (α → ℂ) → Matrix ι ι ℂ) (hint : ∀ i j, Integrable (fun φ => A φ i j) μ)
    (htr : ∀ᵐ φ ∂μ, (A φ).trace = 1) : (matInt μ A).trace = 1 := by
  rw [trace_matInt μ A hint, integral_congr_ae htr]
  simp

theorem cor2_main [Nonempty α] (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμφ : IsUniformPure μφ)
    (μ : Measure (α → ℂ)) (ω : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ)
    (hμ : IsPureStateMeasure μ) (hω : ∀ φ, IsUnitVec φ → IsAlmostIID k r (proj φ) (ω φ))
    (hωint : MatIntegrable μ ω)
    (hrep : (matInt μ ω -
      ((1 - epsPure (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef)
    (Y : Matrix (Fin k → α) (Fin k → α) ℂ) (lam : ℝ)
    (hY : (Y = matInt μ ω ∧ lam = 1 - expBound (Fintype.card α) n k r) ∨
        (Y = matInt (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) ∧
          lam = 1 - (Fintype.card α : ℝ) * k / n)) :
    Y.PosSemidef ∧ Y.trace = 1 ∧ (Y - (lam : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef := by
  have hρpsd := ptraceLast_proj_psd hkn Ψ
  rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · haveI := hμ.1
    refine ⟨?_, ?_, ?_⟩
    · apply matInt_psd_ae μ ω _ hωint
      filter_upwards [hμ.2] with φ hφ
      exact (almostIID_state _ _ (hω φ hφ)).1
    · apply trace_matInt_one μ ω hωint
      filter_upwards [hμ.2] with φ hφ
      exact (almostIID_state _ _ (hω φ hφ)).2
    · have hle := eps_bound (Fintype.card α) n k r Fintype.card_pos hrk hkn
      have e : matInt μ ω - ((1 - expBound (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) =
          (matInt μ ω - ((1 - epsPure (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)) +
          ((expBound (Fintype.card α) n k r - epsPure (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [e]
      exact hrep.add (SchAux.smul_psd hρpsd _ (sub_nonneg.mpr hle))
  · obtain ⟨⟨hprob, hae⟩, hint, hpsd⟩ := C1Aux.cor1_main hkn Ψ hΨ hsym μφ hμφ
    haveI := hprob
    refine ⟨?_, ?_, hpsd⟩
    · exact matInt_psd _ _ (fun φ => by rw [tpow_proj_eq]; exact proj_psd _) hint
    · apply trace_matInt_one _ _ hint
      filter_upwards [hae] with φ hφ
      exact (tpow_state φ hφ).2

end C2Aux

theorem solution {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n k r : ℕ) (hrk : r ≤ k) (hkn : k ≤ n) (Ψ : (Fin n → α) → ℂ) (hΨ : IsUnitVec Ψ)
    (hsym : IsSymVec Ψ) (μφ : Measure (α → ℂ)) (hμφ : IsUniformPure μφ)
    (μ : Measure (α → ℂ)) (ω : (α → ℂ) → Matrix (Fin k → α) (Fin k → α) ℂ)
    (hμ : IsPureStateMeasure μ) (hω : ∀ φ, IsUnitVec φ → IsAlmostIID k r (proj φ) (ω φ))
    (hωint : MatIntegrable μ ω)
    (hrep : (matInt μ ω -
      ((1 - epsPure (Fintype.card α) n k r : ℝ) : ℂ) • ptraceLast hkn (proj Ψ)).PosSemidef) :
    ∀ (Y : Matrix (Fin k → α) (Fin k → α) ℂ) (lam : ℝ),
      (Y = matInt μ ω ∧ lam = 1 - expBound (Fintype.card α) n k r) ∨
        (Y = matInt (corMeasure μφ n (proj Ψ)) (fun φ => tpow k (proj φ)) ∧
          lam = 1 - (Fintype.card α : ℝ) * k / n) →
      -- general distance measure
      (∀ (dist : Matrix (Fin k → α) (Fin k → α) ℂ → Matrix (Fin k → α) (Fin k → α) ℂ → EReal)
          (f : ℝ → EReal),
          (∀ (ρ σ : Matrix (Fin k → α) (Fin k → α) ℂ) (l : ℝ), IsState ρ → IsState σ →
            (σ - (l : ℂ) • ρ).PosSemidef → dist ρ σ ≤ f l) →
          dist (ptraceLast hkn (proj Ψ)) Y ≤ f lam) ∧
      -- item 1: norms
      (∀ nrm : Matrix (Fin k → α) (Fin k → α) ℂ → ℝ,
          (∀ X Z, nrm (X + Z) ≤ nrm X + nrm Z) → (∀ (c : ℝ) X, nrm ((c : ℂ) • X) = |c| * nrm X) →
          nrm (ptraceLast hkn (proj Ψ) - Y) ≤
            (1 - lam) * ⨆ (ρ : State (Fin k → α)) (σ : State (Fin k → α)), nrm (ρ.1 - σ.1)) ∧
      (∀ p : ℝ≥0∞, 1 ≤ p →
          WHMultiplicativity.schattenNorm p (ptraceLast hkn (proj Ψ) - Y) ≤
            (2 : ℝ) ^ (1 / p).toReal * (1 - lam)) ∧
      -- item 2: anti-monotone divergences with the scaling property
      (0 < lam →
        ∀ Dv : Matrix (Fin k → α) (Fin k → α) ℂ → Matrix (Fin k → α) (Fin k → α) ℂ → EReal,
          (∀ ρ σ₁ σ₂, IsState ρ → σ₁.PosSemidef → (σ₂ - σ₁).PosSemidef → Dv ρ σ₂ ≤ Dv ρ σ₁) →
          (∀ ρ (l : ℝ), IsState ρ → 0 < l → Dv ρ ((l : ℂ) • ρ) = ((-Real.log l : ℝ) : EReal)) →
          Dv (ptraceLast hkn (proj Ψ)) Y ≤ ((-Real.log lam : ℝ) : EReal)) ∧
      -- item 3: smoothed max-divergence and hypothesis-testing divergence
      (0 < lam → ∀ ε : ℝ, 0 ≤ ε → ε < 1 →
          DmaxSmoothTD ε (ptraceLast hkn (proj Ψ)) Y ≤
              ((-Real.log lam + Real.log (1 - ε) : ℝ) : EReal) ∧
          DmaxSmoothPD ε (ptraceLast hkn (proj Ψ)) Y ≤
              ((-Real.log lam + Real.log (1 - ε ^ 2) : ℝ) : EReal) ∧
          DH ε (ptraceLast hkn (proj Ψ)) Y ≤
              ((-Real.log lam - Real.log (1 - ε) : ℝ) : EReal)) := by
  intro Y lam hY
  obtain ⟨hYpsd, hYtr, hYl⟩ := C2Aux.cor2_main n k r hrk hkn Ψ hΨ hsym μφ hμφ μ ω hμ hω hωint hrep Y lam hY
  have hρ : (ptraceLast hkn (proj Ψ)).PosSemidef ∧ (ptraceLast hkn (proj Ψ)).trace = 1 :=
    ⟨C1Aux.ptraceLast_proj_psd hkn Ψ, by rw [T4Aux.trace_ptraceLast, T4Aux.trace_proj_unit Ψ hΨ]⟩
  exact SchAux.conclusions hρ ⟨hYpsd, hYtr⟩ lam hYl
