-- Prove2me | solution 1 for WitnessExpansion.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T11:46:34.03057+00:00
-- url     : https://prove2.me/submissions/3b1e70d2-a067-452e-9656-1204ad7b43e6

import Mathlib
import Definitions.hex_f4.hex_66.Def_WitnessExpansion_Coherence

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

theorem diag_of_mem (d : ℕ) {U : unitaryGroup (Fin d) ℂ} (hU : U ∈ diagUnitaries d) :
    ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
  unfold diagUnitaries at hU
  induction hU using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨θ, hθ⟩ := hx
    intro i j hij
    rw [hθ]; simp [diagU, Matrix.diagonal_apply_ne _ hij]
  | one => intro i j hij; simp [Matrix.one_apply_ne hij]
  | mul x y _ _ hx hy =>
    intro i j hij
    show (((x : Matrix (Fin d) (Fin d) ℂ)) * (y : Matrix (Fin d) (Fin d) ℂ)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · subst hk; rw [hy _ _ hij]; simp
    · rw [hx _ _ (Ne.symm hk)]; simp
  | inv x _ hx =>
    intro i j hij
    rw [Matrix.UnitaryGroup.inv_val]
    simp [Matrix.star_apply, hx j i (Ne.symm hij)]

theorem diag_of_closure (d : ℕ) {U : unitaryGroup (Fin d) ℂ}
    (hU : U ∈ (diagUnitaries d).topologicalClosure) :
    ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
  intro i j hij
  have hcl : IsClosed {V : unitaryGroup (Fin d) ℂ | (V : Matrix (Fin d) (Fin d) ℂ) i j = 0} := by
    refine isClosed_eq ?_ continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hsub : ((diagUnitaries d : Subgroup (unitaryGroup (Fin d) ℂ)) : Set _) ⊆
      {V : unitaryGroup (Fin d) ℂ | (V : Matrix (Fin d) (Fin d) ℂ) i j = 0} :=
    fun V hV => diag_of_mem d hV i j hij
  have := closure_minimal hsub hcl
  refine this ?_
  have h2 := hU
  rwa [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at h2

theorem unit_diag (d : ℕ) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) (j : Fin d) :
    star ((U : Matrix (Fin d) (Fin d) ℂ) j j) * (U : Matrix (Fin d) (Fin d) ℂ) j j = 1 := by
  have h := congrArg (fun M => M j j) (Matrix.mem_unitaryGroup_iff'.mp U.2)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro k _ hk; rw [hU k j hk]; simp
  · simp


def chiF {d : ℕ} (m : Fin d × Fin d → ℕ) (U : unitaryGroup (Fin d) ℂ) : ℂ :=
  ∏ p : Fin d × Fin d, ((U : Matrix (Fin d) (Fin d) ℂ) p.1 p.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) p.2 p.2)) ^ (m p)

def Bal {d : ℕ} (m : Fin d × Fin d → ℕ) : Prop := ∀ j, ∑ k, m (j, k) = ∑ k, m (k, j)

theorem prod_aux {d : ℕ} (u : Fin d → ℂ) (hu : ∀ j, u j ≠ 0) (m : Fin d × Fin d → ℕ) :
    ∏ p : Fin d × Fin d, (u p.1 * (u p.2)⁻¹) ^ (m p) =
      ∏ j, u j ^ (((∑ k, m (j, k) : ℕ) : ℤ) - ((∑ k, m (k, j) : ℕ) : ℤ)) := by
  rw [Fintype.prod_prod_type]
  simp only [mul_pow]
  simp only [Finset.prod_mul_distrib]
  have h1 : ∏ j, ∏ k, u j ^ m (j, k) = ∏ j, u j ^ (∑ k, m (j, k)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  have h2 : ∏ j, ∏ k, (u k)⁻¹ ^ m (j, k) = ∏ j, (u j)⁻¹ ^ (∑ k, m (k, j)) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_pow_eq_pow_sum]
  rw [h1, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_sub₀ (hu j), zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]

theorem chi_eq {d : ℕ} (m : Fin d × Fin d → ℕ) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    chiF m U = ∏ j, ((U : Matrix (Fin d) (Fin d) ℂ) j j) ^
      (((∑ k, m (j, k) : ℕ) : ℤ) - ((∑ k, m (k, j) : ℕ) : ℤ)) := by
  have h1 := unit_diag d hU
  have hne : ∀ j, (U : Matrix (Fin d) (Fin d) ℂ) j j ≠ 0 := fun j h => by
    have := h1 j; rw [h] at this; simp at this
  have hinv : ∀ j, star ((U : Matrix (Fin d) (Fin d) ℂ) j j) = ((U : Matrix (Fin d) (Fin d) ℂ) j j)⁻¹ :=
    fun j => eq_inv_of_mul_eq_one_left (h1 j)
  unfold chiF
  simp only [hinv]
  exact prod_aux _ hne m

theorem chi_balanced {d : ℕ} {m : Fin d × Fin d → ℕ} (hm : Bal m) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) : chiF m U = 1 := by
  rw [chi_eq m hU]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [hm j]; simp

theorem chi_mul {d : ℕ} (m : Fin d × Fin d → ℕ) {h : unitaryGroup (Fin d) ℂ}
    (hh : ∀ i j, i ≠ j → (h : Matrix (Fin d) (Fin d) ℂ) i j = 0) (g : unitaryGroup (Fin d) ℂ) :
    chiF m (h * g) = chiF m h * chiF m g := by
  have hd : ∀ j, ((h * g : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) j j =
      (h : Matrix (Fin d) (Fin d) ℂ) j j * (g : Matrix (Fin d) (Fin d) ℂ) j j := by
    intro j
    show ((h : Matrix (Fin d) (Fin d) ℂ) * (g : Matrix (Fin d) (Fin d) ℂ)) j j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hk; rw [hh j k (Ne.symm hk)]; simp
    · simp
  unfold chiF
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hd, hd, star_mul', ← mul_pow]
  ring

def diagUU (d : ℕ) (θ : Fin d → ℝ) : unitaryGroup (Fin d) ℂ :=
  ⟨diagU d θ, by
    rw [Matrix.mem_unitaryGroup_iff']
    unfold diagU
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    ext k
    simp [← Complex.exp_conj, ← Complex.exp_add]⟩

theorem diagUU_mem (d : ℕ) (θ : Fin d → ℝ) : diagUU d θ ∈ (diagUnitaries d).topologicalClosure :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨θ, rfl⟩)



def muG (d : ℕ) : Measure ((diagUnitaries d).topologicalClosure) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (diagUnitaries d).topologicalClosure)

instance muG_prob (d : ℕ) : IsProbabilityMeasure (muG d) :=
  ⟨by
    have := Measure.haarMeasure_self (G := (diagUnitaries d).topologicalClosure)
      (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (diagUnitaries d).topologicalClosure))
    simpa [muG] using this⟩

instance muG_inv (d : ℕ) : (muG d).IsMulLeftInvariant := by
  unfold muG; infer_instance

theorem haarProb_eq (d : ℕ) : haarProb (diagUnitaries d) = (muG d).map Subtype.val := rfl

theorem chiF_cont {d : ℕ} (m : Fin d × Fin d → ℕ) : Continuous (chiF m) := by
  unfold chiF
  refine continuous_finset_prod _ fun p _ => ?_
  refine Continuous.pow (Continuous.mul ?_ (continuous_star.comp ?_)) _
  · exact (continuous_apply p.1).comp ((continuous_apply p.1).comp continuous_subtype_val)
  · exact (continuous_apply p.2).comp ((continuous_apply p.2).comp continuous_subtype_val)

theorem integral_haarProb {d : ℕ} (f : unitaryGroup (Fin d) ℂ → ℂ) (hf : Continuous f) :
    ∫ U, f U ∂(haarProb (diagUnitaries d)) = ∫ g, f g.1 ∂(muG d) := by
  rw [haarProb_eq, integral_map measurable_subtype_coe.aemeasurable hf.aestronglyMeasurable]

theorem chi_int_bal {d : ℕ} {m : Fin d × Fin d → ℕ} (hm : Bal m) :
    ∫ U, chiF m U ∂(haarProb (diagUnitaries d)) = 1 := by
  rw [integral_haarProb _ (chiF_cont m)]
  have : ∀ g : (diagUnitaries d).topologicalClosure, chiF m g.1 = 1 :=
    fun g => chi_balanced hm (diag_of_closure d g.2)
  simp [this]

theorem chi_int_unbal {d : ℕ} {m : Fin d × Fin d → ℕ} (hm : ¬ Bal m) :
    ∫ U, chiF m U ∂(haarProb (diagUnitaries d)) = 0 := by
  rw [integral_haarProb _ (chiF_cont m)]
  unfold Bal at hm
  push_neg at hm
  obtain ⟨j0, hj0⟩ := hm
  set e : ℤ := ((∑ k, m (j0, k) : ℕ) : ℤ) - ((∑ k, m (k, j0) : ℕ) : ℤ) with he
  have hne : e ≠ 0 := by
    intro h; apply hj0; omega
  let θ : Fin d → ℝ := Pi.single j0 (Real.pi / (e : ℝ))
  let h : (diagUnitaries d).topologicalClosure := ⟨diagUU d θ, diagUU_mem d θ⟩
  have hdiag : ∀ i j, i ≠ j → ((diagUU d θ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) i j = 0 := by
    intro i j hij
    show diagU d θ i j = 0
    simp [diagU, Matrix.diagonal_apply_ne _ hij]
  have hchi : chiF m (diagUU d θ) = -1 := by
    rw [chi_eq m hdiag]
    rw [Finset.prod_eq_single j0]
    · have : ((diagUU d θ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) j0 j0 =
          Complex.exp (Complex.I * (((Real.pi / (e : ℝ) : ℝ)) : ℂ)) := by
        show diagU d θ j0 j0 = _
        simp [diagU, θ]
      rw [this, ← he, ← Complex.exp_int_mul]
      have : (e : ℂ) * (Complex.I * ((Real.pi / (e : ℝ) : ℝ) : ℂ)) = Real.pi * Complex.I := by
        have : (e : ℂ) ≠ 0 := by exact_mod_cast hne
        push_cast
        field_simp
      rw [this, Complex.exp_pi_mul_I]
    · intro j _ hj
      have : ((diagUU d θ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) j j = 1 := by
        show diagU d θ j j = _
        simp [diagU, θ, Pi.single_apply, hj]
      rw [this]; simp
    · simp
  have key : ∫ g, chiF m g.1 ∂(muG d) = ∫ g, chiF m (h * g).1 ∂(muG d) :=
    (integral_mul_left_eq_self (fun g : (diagUnitaries d).topologicalClosure => chiF m g.1) h).symm
  have key2 : ∫ g, chiF m (h * g).1 ∂(muG d) = -∫ g, chiF m g.1 ∂(muG d) := by
    have : ∀ g : (diagUnitaries d).topologicalClosure, chiF m (h * g).1 = -1 * chiF m g.1 := by
      intro g
      have := chi_mul m hdiag g.1
      rw [← hchi]; exact this
    simp only [this]
    rw [integral_const_mul]; ring
  have : ∫ g, chiF m g.1 ∂(muG d) = -∫ g, chiF m g.1 ∂(muG d) := key.trans key2
  have h2 : (2 : ℂ) * ∫ g, chiF m g.1 ∂(muG d) = 0 := by linear_combination this
  simpa using h2




def cc {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (p : Fin d × Fin d) : ℂ :=
  if p.1 ≠ p.2 then ρ p.1 p.2 else 0

def coefm {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (m : Fin d × Fin d → ℕ) : ℂ :=
  (Nat.multinomial Finset.univ m : ℂ) * ∏ p, (cc ρ p) ^ (m p)

theorem xi_eq {d : ℕ} (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    xiFun d ρ U = ∑ p : Fin d × Fin d, cc ρ p *
      ((U : Matrix (Fin d) (Fin d) ℂ) p.1 p.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) p.2 p.2)) := by
  have hUd : (U : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun j => (U : Matrix (Fin d) (Fin d) ℂ) j j) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [hU i j h, Matrix.diagonal_apply_ne _ h]
  have hd1 : ((d : ℂ) - 1) ≠ 0 := by
    intro h
    have : (d : ℂ) = 1 := by linear_combination h
    have : d = 1 := by exact_mod_cast this
    omega
  unfold xiFun
  rw [Fintype.sum_prod_type_right]
  set u : Fin d → ℂ := fun j => (U : Matrix (Fin d) (Fin d) ℂ) j j with hu
  have hs : star (U : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun j => star (u j)) := by
    rw [hUd, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp [hu]
  rw [hs]
  conv_lhs => rw [hUd]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply, xiOp]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, cc, hu]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]
    field_simp



theorem xi_cont (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Continuous (xiFun d ρ) := by
  unfold xiFun
  have hv : Continuous (fun U : unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ)) :=
    continuous_subtype_val
  refine continuous_const.mul (Continuous.matrix_trace ?_)
  exact (((hv.star).matrix_mul continuous_const).matrix_mul hv).matrix_mul continuous_const

theorem integral_expand {d : ℕ} (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (ℓ : ℕ) :
    ∫ U, (xiFun d ρ U) ^ ℓ ∂(haarProb (diagUnitaries d)) =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d × Fin d)) ℓ,
        coefm ρ m * ∫ U, chiF m U ∂(haarProb (diagUnitaries d)) := by
  rw [integral_haarProb (fun U => (xiFun d ρ U) ^ ℓ) ((xi_cont d ρ).pow ℓ)]
  have hpt : ∀ g : (diagUnitaries d).topologicalClosure, (xiFun d ρ g.1) ^ ℓ =
      ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d × Fin d)) ℓ, coefm ρ m * chiF m g.1 := by
    intro g
    rw [xi_eq hd ρ (diag_of_closure d g.2), Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold coefm chiF
    simp only [mul_pow, Finset.prod_mul_distrib]
    ring
  simp only [hpt]
  have hint : ∀ m : Fin d × Fin d → ℕ, Integrable (fun g : (diagUnitaries d).topologicalClosure =>
      coefm ρ m * chiF m g.1) (muG d) := by
    intro m
    have hc : Continuous (fun g : (diagUnitaries d).topologicalClosure => coefm ρ m * chiF m g.1) :=
      continuous_const.mul ((chiF_cont m).comp continuous_subtype_val)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum _ fun m _ => hint m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_haarProb _ (chiF_cont m)]




theorem coef_term {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (ℓ : ℕ) (m : Fin d × Fin d → ℕ)
    (hdiag : ∀ j, m (j, j) = 0) (hs : ∑ p, m p = ℓ) :
    coefm ρ m = (ℓ.factorial : ℂ) * ∏ j, ∏ k, (if j ≠ k then ρ j k ^ (m (j, k)) / ((m (j, k)).factorial : ℂ) else 1) := by
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin d × Fin d)) m
  rw [hs] at hspec
  have hspecC : (∏ p, ((m p).factorial : ℂ)) * (Nat.multinomial Finset.univ m : ℂ) = (ℓ.factorial : ℂ) := by
    exact_mod_cast hspec
  have hPf : (∏ p : Fin d × Fin d, ((m p).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by exact_mod_cast Nat.factorial_ne_zero _
  have hA : ∏ p, (cc ρ p) ^ (m p) = ∏ j, ∏ k, (if j ≠ k then ρ j k ^ (m (j, k)) else 1) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
    by_cases h : j = k
    · subst h; simp [hdiag]
    · simp [cc, h]
  have hB : ∏ j, ∏ k, (if j ≠ k then ρ j k ^ (m (j, k)) / ((m (j, k)).factorial : ℂ) else 1) =
      (∏ j, ∏ k, (if j ≠ k then ρ j k ^ (m (j, k)) else 1)) / ∏ p, ((m p).factorial : ℂ) := by
    rw [Fintype.prod_prod_type (f := fun p : Fin d × Fin d => ((m p).factorial : ℂ)), ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : j = k
    · subst h; simp [hdiag]
    · simp [h]
  unfold coefm
  rw [hA, hB]
  field_simp
  linear_combination (∏ j, ∏ k, (if j ≠ k then ρ j k ^ (m (j, k)) else 1)) * hspecC




theorem coefm_zero_of_diag {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (m : Fin d × Fin d → ℕ) (j : Fin d)
    (hj : m (j, j) ≠ 0) : coefm ρ m = 0 := by
  unfold coefm
  rw [Finset.prod_eq_zero (Finset.mem_univ (j, j))]
  · simp
  · simp [cc, hj]

theorem main6 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (ℓ : ℕ) :
    ∫ U, (xiFun d ρ U) ^ ℓ ∂(haarProb (diagUnitaries d)) =
      (ℓ.factorial : ℂ) * eulerianSum d ℓ ρ := by
  classical
  rw [integral_expand hd ρ ℓ]
  have h1 : ∀ m : Fin d × Fin d → ℕ, coefm ρ m * ∫ U, chiF m U ∂(haarProb (diagUnitaries d)) =
      if (Bal m ∧ ∀ j, m (j, j) = 0) then coefm ρ m else 0 := by
    intro m
    by_cases hb : Bal m
    · rw [chi_int_bal hb]
      by_cases hz : ∀ j, m (j, j) = 0
      · simp [hb, hz]
      · push_neg at hz
        obtain ⟨j, hj⟩ := hz
        rw [coefm_zero_of_diag ρ m j hj]
        simp
    · rw [chi_int_unbal hb]; simp [hb]
  simp only [h1]
  rw [← Finset.sum_filter]
  unfold eulerianSum
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun m j k => m (j, k)) (fun M p => M p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hm
    obtain ⟨⟨hsum, -⟩, hb, hz⟩ := hm
    have hle : ∀ j k, m (j, k) < ℓ + 1 := by
      intro j k
      have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (j, k))
      rw [hsum] at this
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨fun j k => ⟨m (j, k), hle j k⟩, Finset.mem_univ _, rfl⟩, hz, hb, ?_⟩
    rw [← hsum, Fintype.sum_prod_type]
  · intro M hM
    obtain ⟨-, hz, hb, hs⟩ := Finset.mem_filter.mp hM
    simp only [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ => Finset.mem_univ _⟩, hb, hz⟩
    rw [Fintype.sum_prod_type]; exact hs
  · intro m _; rfl
  · intro M _; rfl
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_piAntidiag] at hm
    obtain ⟨⟨hsum, -⟩, hb, hz⟩ := hm
    rw [coef_term ρ ℓ m hz hsum]


def cc2 (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (p : Fin d × Fin d) : ℂ :=
  if p.1 ≠ p.2 then ρ p.1 p.2 else 0

theorem xi_expand2 (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) {U : unitaryGroup (Fin d) ℂ}
    (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    xiFun d ρ U = ∑ p : Fin d × Fin d, cc2 d ρ p *
      ((U : Matrix (Fin d) (Fin d) ℂ) p.1 p.1 * star ((U : Matrix (Fin d) (Fin d) ℂ) p.2 p.2)) := by
  have hUd : (U : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal (fun j => (U : Matrix (Fin d) (Fin d) ℂ) j j) := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, hU i j h]
  obtain ⟨u, hu⟩ : ∃ u : Fin d → ℂ, (U : Matrix (Fin d) (Fin d) ℂ) = Matrix.diagonal u := ⟨_, hUd⟩
  have hd1 : ((d : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    intro h
    have h2 : (d : ℝ) = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have key : ∀ i j, (star (Matrix.diagonal u) * xiOp d * Matrix.diagonal u) i j =
      star (u i) * xiOp d i j * u j := by
    intro i j
    rw [Matrix.mul_diagonal, star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul]
    simp
  unfold xiFun
  rw [hu]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have h2 : ∀ i, (star (Matrix.diagonal u) * xiOp d * Matrix.diagonal u * ρ) i i =
      ∑ j, (star (Matrix.diagonal u) * xiOp d * Matrix.diagonal u) i j * ρ j i :=
    fun i => Matrix.mul_apply
  simp only [h2, key]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [xiOp, cc2]
  · simp only [xiOp, cc2, h, ne_eq, not_false_eq_true, if_true, Matrix.diagonal_apply_eq]
    have h' : j ≠ i := Ne.symm h
    simp only [h', not_false_eq_true, if_true]
    field_simp

theorem integrable_hp {d : ℕ} (f : unitaryGroup (Fin d) ℂ → ℂ) (hf : Continuous f) :
    MeasureTheory.Integrable f (haarProb (diagUnitaries d)) := by
  rw [haarProb_eq]
  refine (MeasureTheory.integrable_map_measure hf.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable).2 ?_
  exact (hf.comp continuous_subtype_val).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance hp_prob (d : ℕ) : MeasureTheory.IsProbabilityMeasure (haarProb (diagUnitaries d)) := by
  rw [haarProb_eq]
  exact ⟨by rw [MeasureTheory.Measure.map_apply measurable_subtype_coe MeasurableSet.univ]; simp⟩

theorem int_congr_closure {d : ℕ} (f1 f2 : unitaryGroup (Fin d) ℂ → ℂ) (h1 : Continuous f1)
    (h2 : Continuous f2) (h : ∀ g ∈ (diagUnitaries d).topologicalClosure, f1 g = f2 g) :
    ∫ U, f1 U ∂(haarProb (diagUnitaries d)) = ∫ U, f2 U ∂(haarProb (diagUnitaries d)) := by
  rw [integral_haarProb f1 h1, integral_haarProb f2 h2]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun g => h g.1 g.2)

theorem xi_conj (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.IsHermitian)
    {U : unitaryGroup (Fin d) ℂ} (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    star (xiFun d ρ U) = xiFun d ρ U := by
  rw [xi_expand2 d hd ρ hU]
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
  obtain ⟨a, b⟩ := p
  simp only [star_mul', Equiv.prodComm_apply, Prod.swap_prod_mk, star_star]
  have : star (cc2 d ρ (a, b)) = cc2 d ρ (b, a) := by
    by_cases h : a = b
    · simp [cc2, h]
    · have h' : b ≠ a := Ne.symm h
      simp only [cc2, h, h', ne_eq, not_false_eq_true, if_true]
      exact hρ.apply b a
  rw [this]
  ring

theorem trace_std (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (htr : ρ.trace = 1)
    (U : unitaryGroup (Fin d) ℂ) :
    (star (U : Matrix (Fin d) (Fin d) ℂ) * xiStd d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ).trace =
      1 - xiFun d ρ U / ((d : ℂ) - 1) := by
  have hd1 : ((d : ℂ) - 1) ≠ 0 := by
    have : (1 : ℝ) < d := by exact_mod_cast hd
    intro h
    have h2 : (d : ℝ) = 1 := by
      have := congrArg Complex.re h
      simpa [sub_eq_zero] using this
    linarith
  have hu : star (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.2
  unfold xiStd xiFun
  rw [mul_div_cancel_left₀ _ hd1]
  have : star (U : Matrix (Fin d) (Fin d) ℂ) * (1 - xiOp d) * (U : Matrix (Fin d) (Fin d) ℂ) * ρ =
      ρ - star (U : Matrix (Fin d) (Fin d) ℂ) * xiOp d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ := by
    have e : star (U : Matrix (Fin d) (Fin d) ℂ) * (1 - xiOp d) * (U : Matrix (Fin d) (Fin d) ℂ) =
        1 - star (U : Matrix (Fin d) (Fin d) ℂ) * xiOp d * (U : Matrix (Fin d) (Fin d) ℂ) := by
      rw [mul_sub, sub_mul, mul_one, hu]
    rw [e, sub_mul, one_mul]
  rw [this, Matrix.trace_sub, htr]

theorem wexp_cast (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsState ρ)
    {U : unitaryGroup (Fin d) ℂ} (hU : ∀ i j, i ≠ j → (U : Matrix (Fin d) (Fin d) ℂ) i j = 0) :
    ((wexp (xiStd d) U ρ : ℝ) : ℂ) = 1 - xiFun d ρ U * ((d : ℂ) - 1)⁻¹ := by
  have hT := trace_std d hd ρ hρ.2 U
  have hx := xi_conj d hd ρ hρ.1.isHermitian hU
  have hre : (((star (U : Matrix (Fin d) (Fin d) ℂ) * xiStd d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ).trace.re : ℝ) : ℂ) =
      (star (U : Matrix (Fin d) (Fin d) ℂ) * xiStd d * (U : Matrix (Fin d) (Fin d) ℂ) * ρ).trace := by
    rw [Complex.conj_eq_iff_re.symm, hT]
    simp only [Complex.star_def] at hx
    simp [map_sub, map_div₀, hx, div_eq_mul_inv]
  unfold wexp
  rw [hre, hT, div_eq_mul_inv]

theorem wexp_cont (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (fun U : unitaryGroup (Fin d) ℂ => wexp (xiStd d) U ρ) := by
  unfold wexp
  have hv : Continuous (fun U : unitaryGroup (Fin d) ℂ => (U : Matrix (Fin d) (Fin d) ℂ)) :=
    continuous_subtype_val
  fun_prop

theorem moment_gen (d : ℕ) (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsState ρ) (α : ℕ) :
    ((weMoment (xiStd d) (diagUnitaries d) α ρ : ℝ) : ℂ) =
      ∑ ℓ ∈ Finset.range (α + 1), (α.choose ℓ : ℂ) * (-1 / ((d : ℂ) - 1)) ^ ℓ *
        ((ℓ.factorial : ℂ) * eulerianSum d ℓ ρ) := by
  unfold weMoment
  have h1 : ((∫ U, (wexp (xiStd d) U ρ) ^ α ∂(haarProb (diagUnitaries d)) : ℝ) : ℂ) =
      ∫ U, (((wexp (xiStd d) U ρ) ^ α : ℝ) : ℂ) ∂(haarProb (diagUnitaries d)) :=
    (integral_ofReal).symm
  rw [h1]
  have hc : Continuous (fun U : unitaryGroup (Fin d) ℂ => (((wexp (xiStd d) U ρ) ^ α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((wexp_cont d ρ).pow α)
  set c : ℂ := ((d : ℂ) - 1)⁻¹ with hcdef
  have hxc := xi_cont d ρ
  have hcont2 : Continuous (fun U : unitaryGroup (Fin d) ℂ =>
      ∑ ℓ ∈ Finset.range (α + 1), ((-c) ^ ℓ * (α.choose ℓ : ℂ)) * (xiFun d ρ U) ^ ℓ) := by
    fun_prop
  rw [int_congr_closure _ _ hc hcont2
    (fun g hg => by
      have := wexp_cast d hd ρ hρ (diag_of_closure d hg)
      push_cast
      rw [this]
      rw [show (1 : ℂ) - xiFun d ρ g * c = (-c * xiFun d ρ g) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [one_pow, mul_one, mul_pow]
      ring)]
  rw [MeasureTheory.integral_finset_sum]
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [MeasureTheory.integral_const_mul, main6 d hd ρ ℓ]
    have e : (-1 / ((d : ℂ) - 1)) = -c := by rw [hcdef, neg_div, div_eq_mul_inv, one_mul]
    rw [e]
    ring
  · intro ℓ _
    exact (integrable_hp _ ((hxc.pow ℓ).const_mul _))

theorem moment_incoh (d : ℕ) (hd : 2 ≤ d) (σ : Matrix (Fin d) (Fin d) ℂ) (hσ : σ ∈ incoherent d)
    (α : ℕ) : weMoment (xiStd d) (diagUnitaries d) α σ = 1 := by
  apply Complex.ofReal_injective
  unfold weMoment
  have h1 : ((∫ U, (wexp (xiStd d) U σ) ^ α ∂(haarProb (diagUnitaries d)) : ℝ) : ℂ) =
      ∫ U, (((wexp (xiStd d) U σ) ^ α : ℝ) : ℂ) ∂(haarProb (diagUnitaries d)) :=
    (integral_ofReal).symm
  rw [h1]
  have hc : Continuous (fun U : unitaryGroup (Fin d) ℂ => (((wexp (xiStd d) U σ) ^ α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((wexp_cont d σ).pow α)
  rw [int_congr_closure _ (fun _ => (1 : ℂ)) hc continuous_const
    (fun g hg => by
      have hU := diag_of_closure d hg
      have := wexp_cast d hd σ hσ.1 hU
      have hx : xiFun d σ g = 0 := by
        rw [xi_expand2 d hd σ hU]
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases h : p.1 ≠ p.2
        · simp [cc2, h, hσ.2 p.1 p.2 h]
        · simp [cc2, h]
      push_cast
      rw [this, hx]; simp)]
  simp

theorem thresh_gen (d : ℕ) (hd : 2 ≤ d) (α : ℕ) :
    weThreshold (xiStd d) (diagUnitaries d) α (incoherent d) = 1 := by
  have h0 : ((d : ℂ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ∈ incoherent d := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine Matrix.PosSemidef.one.smul ?_
      have : (0 : ℝ) ≤ ((d : ℝ))⁻¹ := by positivity
      have e : ((d : ℂ))⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [e]; exact Complex.zero_le_real.mpr this
    · have hd0 : (d : ℂ) ≠ 0 := by
        have : (d : ℕ) ≠ 0 := by omega
        exact_mod_cast this
      simp [Matrix.trace_smul]
      field_simp
    · intro j k h
      simp [Matrix.one_apply_ne h]
  have himg : (fun σ => weNorm (xiStd d) (diagUnitaries d) α σ) '' incoherent d = {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    have n1 : ∀ σ ∈ incoherent d, weNorm (xiStd d) (diagUnitaries d) α σ = 1 := by
      intro σ hσ
      unfold weNorm
      rw [moment_incoh d hd σ hσ α]; simp
    constructor
    · rintro ⟨σ, hσ, rfl⟩; exact n1 σ hσ
    · intro hx; subst hx; exact ⟨_, h0, n1 _ h0⟩
  unfold weThreshold
  rw [himg, csSup_singleton]

theorem main (d : ℕ) (hd : 2 ≤ d) (α : ℕ) (hα : 1 ≤ α) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsState ρ) :
    ((weMoment (xiStd d) (diagUnitaries d) α ρ : ℝ) : ℂ) =
      ∑ ℓ ∈ Finset.range (α + 1), (α.choose ℓ : ℂ) * (-1 / ((d : ℂ) - 1)) ^ ℓ *
        ((ℓ.factorial : ℂ) * eulerianSum d ℓ ρ) ∧
    weThreshold (xiStd d) (diagUnitaries d) α (incoherent d) = 1 :=
  ⟨moment_gen d hd ρ hρ α, thresh_gen d hd α⟩

end WitnessExpansion

set_option autoImplicit false

theorem solution (d : ℕ) (hd : 2 ≤ d) (α : ℕ) (hα : 1 ≤ α) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : WitnessExpansion.IsState ρ) :
    ((WitnessExpansion.weMoment (WitnessExpansion.xiStd d) (WitnessExpansion.diagUnitaries d) α ρ : ℝ) : ℂ) =
      ∑ ℓ ∈ Finset.range (α + 1), (α.choose ℓ : ℂ) * (-1 / ((d : ℂ) - 1)) ^ ℓ *
        ((ℓ.factorial : ℂ) * WitnessExpansion.eulerianSum d ℓ ρ) ∧
    WitnessExpansion.weThreshold (WitnessExpansion.xiStd d) (WitnessExpansion.diagUnitaries d) α
      (WitnessExpansion.incoherent d) = 1 :=
  WitnessExpansion.main d hd α hα ρ hρ
