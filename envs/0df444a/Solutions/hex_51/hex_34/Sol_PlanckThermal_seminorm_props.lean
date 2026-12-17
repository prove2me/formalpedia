-- Prove2me | solution 1 for PlanckThermal.seminorm_props
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:34:53.40332+00:00
-- url     : https://prove2.me/submissions/4dbe4c2c-9de5-4312-a0be-8b3a5f95defe

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix
open scoped ComplexOrder

open PlanckThermal
open scoped Pointwise

variable {d : Type} [Fintype d] [DecidableEq d]

private lemma norm_le_one_of_unit (v : d → ℂ) (hv : star v ⬝ᵥ v = 1) (i : d) : ‖v i‖ ≤ 1 := by
  have hsum : ∑ j, ‖v j‖ ^ 2 = 1 := by
    have h := congrArg Complex.re hv
    have e : star v ⬝ᵥ v = ∑ j, ((‖v j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [e, Complex.re_sum] at h
    simpa only [Complex.ofReal_re, Complex.one_re] using h
  have hle : ‖v i‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  nlinarith [norm_nonneg (v i)]

private lemma rayleigh_bound (A : Matrix d d ℂ) (v : d → ℂ) (hv : star v ⬝ᵥ v = 1) :
    |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ ∑ i, ∑ j, ‖A i j‖ := by
  calc |(star v ⬝ᵥ (A *ᵥ v)).re| ≤ ‖star v ⬝ᵥ (A *ᵥ v)‖ := Complex.abs_re_le_norm _
    _ = ‖∑ i, star (v i) * ∑ j, A i j * v j‖ := by
        simp only [dotProduct, mulVec, Pi.star_apply]
    _ ≤ ∑ i, ‖star (v i) * ∑ j, A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖A i j‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_star]
        have hinner : ‖∑ j, A i j * v j‖ ≤ ∑ j, ‖A i j‖ := by
          calc ‖∑ j, A i j * v j‖ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
            _ ≤ ∑ j, ‖A i j‖ := Finset.sum_le_sum (fun j _ => by
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_unit v hv j))
        calc ‖v i‖ * ‖∑ j, A i j * v j‖ ≤ 1 * ∑ j, ‖A i j‖ :=
              mul_le_mul (norm_le_one_of_unit v hv i) hinner (norm_nonneg _) zero_le_one
          _ = ∑ j, ‖A i j‖ := one_mul _

private lemma rayleigh_bddAbove (A : Matrix d d ℂ) : BddAbove (rayleighSet A) := by
  refine ⟨∑ i, ∑ j, ‖A i j‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  exact le_trans (le_abs_self _) (rayleigh_bound A v hv)

private lemma rayleigh_bddBelow (A : Matrix d d ℂ) : BddBelow (rayleighSet A) := by
  refine ⟨-∑ i, ∑ j, ‖A i j‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have := rayleigh_bound A v hv
  rw [abs_le] at this
  exact this.1

private lemma exists_unit [Nonempty d] : ∃ v : d → ℂ, star v ⬝ᵥ v = 1 := by
  obtain ⟨j⟩ := ‹Nonempty d›
  refine ⟨Pi.single j 1, ?_⟩
  simp [dotProduct, Pi.single_apply]

private lemma rayleigh_nonempty [Nonempty d] (A : Matrix d d ℂ) : (rayleighSet A).Nonempty := by
  obtain ⟨v, hv⟩ := exists_unit (d := d)
  exact ⟨_, v, hv, rfl⟩

private lemma rayleigh_empty [IsEmpty d] (A : Matrix d d ℂ) : rayleighSet A = ∅ := by
  ext r
  simp only [rayleighSet, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro v hv
  simp [dotProduct] at hv

private lemma spec_empty [IsEmpty d] (A : Matrix d d ℂ) : specSeminorm A = 0 := by
  simp [specSeminorm, lamMax, lamMin, rayleigh_empty]

private lemma rayleigh_smul (A : Matrix d d ℂ) (η : ℝ) :
    rayleighSet ((η : ℂ) • A) = η • rayleighSet A := by
  have key : ∀ v : d → ℂ, (star v ⬝ᵥ (((η : ℂ) • A) *ᵥ v)).re = η * (star v ⬝ᵥ (A *ᵥ v)).re := by
    intro v
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ext r
  simp only [rayleighSet, Set.mem_smul_set, Set.mem_setOf_eq, smul_eq_mul]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(star v ⬝ᵥ (A *ᵥ v)).re, ⟨v, hv, rfl⟩, (key v).symm⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (key v).symm⟩

private lemma unit_eig (A : Matrix d d ℂ) (hA : A.IsHermitian) (i : d) :
    star ⇑(hA.eigenvectorBasis i) ⬝ᵥ ⇑(hA.eigenvectorBasis i) = 1 := by
  rw [dotProduct_comm]
  have h := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis i) (hA.eigenvectorBasis i)
  rw [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 i] at h
  simpa using h.symm

theorem solution {d : Type} [Fintype d] [DecidableEq d] :
    (∀ (A : Matrix d d ℂ), A.IsHermitian → ∀ η : ℝ,
        specSeminorm ((η : ℂ) • A) = |η| * specSeminorm A) ∧
    (∀ (A B : Matrix d d ℂ), A.IsHermitian → B.IsHermitian →
        specSeminorm (A + B) ≤ specSeminorm A + specSeminorm B) ∧
    (∀ (A : Matrix d d ℂ), A.IsHermitian →
        (specSeminorm A = 0 ↔ ∃ c : ℝ, A = (c : ℂ) • (1 : Matrix d d ℂ))) ∧
    (∀ (β η : ℝ) (H : Matrix d d ℂ), H.IsHermitian →
        gibbs β (H + (η : ℂ) • (1 : Matrix d d ℂ)) = gibbs β H) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- homogeneity
    intro A _ η
    unfold specSeminorm lamMax lamMin
    rw [rayleigh_smul A η]
    rcases le_total 0 η with hη | hη
    · rw [Real.sSup_smul_of_nonneg hη, Real.sInf_smul_of_nonneg hη, abs_of_nonneg hη,
        smul_eq_mul, smul_eq_mul]
      ring
    · rw [Real.sSup_smul_of_nonpos hη, Real.sInf_smul_of_nonpos hη, abs_of_nonpos hη,
        smul_eq_mul, smul_eq_mul]
      ring
  · -- triangle inequality
    intro A B _ _
    rcases isEmpty_or_nonempty d with hd | hd
    · rw [spec_empty, spec_empty, spec_empty]
      simp
    · unfold specSeminorm lamMax lamMin
      have hsup : sSup (rayleighSet (A + B)) ≤ sSup (rayleighSet A) + sSup (rayleighSet B) := by
        apply csSup_le (rayleigh_nonempty (A + B))
        rintro r ⟨v, hv, rfl⟩
        rw [add_mulVec, dotProduct_add, Complex.add_re]
        exact add_le_add (le_csSup (rayleigh_bddAbove A) ⟨v, hv, rfl⟩)
          (le_csSup (rayleigh_bddAbove B) ⟨v, hv, rfl⟩)
      have hinf : sInf (rayleighSet A) + sInf (rayleighSet B) ≤ sInf (rayleighSet (A + B)) := by
        apply le_csInf (rayleigh_nonempty (A + B))
        rintro r ⟨v, hv, rfl⟩
        rw [add_mulVec, dotProduct_add, Complex.add_re]
        exact add_le_add (csInf_le (rayleigh_bddBelow A) ⟨v, hv, rfl⟩)
          (csInf_le (rayleigh_bddBelow B) ⟨v, hv, rfl⟩)
      linarith
  · -- kernel
    intro A hA
    rcases isEmpty_or_nonempty d with hd | hd
    · constructor
      · intro _
        exact ⟨0, Subsingleton.elim _ _⟩
      · intro _
        exact spec_empty A
    · constructor
      · intro h0
        set c := sSup (rayleighSet A) with hc
        have hinf : sInf (rayleighSet A) = c := by
          unfold specSeminorm lamMax lamMin at h0
          linarith
        have hall : ∀ v : d → ℂ, star v ⬝ᵥ v = 1 → (star v ⬝ᵥ (A *ᵥ v)).re = c := by
          intro v hv
          have h1 : (star v ⬝ᵥ (A *ᵥ v)).re ≤ c := le_csSup (rayleigh_bddAbove A) ⟨v, hv, rfl⟩
          have h2 : sInf (rayleighSet A) ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
            csInf_le (rayleigh_bddBelow A) ⟨v, hv, rfl⟩
          linarith
        have heig : ∀ i, hA.eigenvalues i = c := by
          intro i
          rw [hA.eigenvalues_eq i]
          exact hall _ (unit_eig A hA i)
        refine ⟨c, ?_⟩
        have hdiag : diagonal (RCLike.ofReal ∘ hA.eigenvalues) = (c : ℂ) • (1 : Matrix d d ℂ) := by
          rw [smul_one_eq_diagonal]
          congr 1
          funext i
          simp [heig i]
        conv_lhs => rw [hA.spectral_theorem]
        rw [hdiag, map_smul, map_one]
      · rintro ⟨c, rfl⟩
        have hS : rayleighSet ((c : ℂ) • (1 : Matrix d d ℂ)) = {c} := by
          ext r
          simp only [rayleighSet, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨v, hv, rfl⟩
            rw [smul_mulVec, one_mulVec, dotProduct_smul, hv]
            simp
          · rintro rfl
            obtain ⟨v, hv⟩ := exists_unit (d := d)
            refine ⟨v, hv, ?_⟩
            rw [smul_mulVec, one_mulVec, dotProduct_smul, hv]
            simp
        unfold specSeminorm lamMax lamMin
        rw [hS, csSup_singleton, csInf_singleton, sub_self]
  · -- Gibbs state invariance
    intro β η H _
    unfold gibbs
    have hsplit : -((β : ℂ) • (H + (η : ℂ) • (1 : Matrix d d ℂ))) =
        -((β : ℂ) • H) + (-((β : ℂ) * η)) • (1 : Matrix d d ℂ) := by
      rw [smul_add, smul_smul, neg_add, neg_smul]
    have hcomm : Commute (-((β : ℂ) • H)) ((-((β : ℂ) * η)) • (1 : Matrix d d ℂ)) :=
      (Commute.one_right _).smul_right _
    have hexp1 : NormedSpace.exp ((-((β : ℂ) * η)) • (1 : Matrix d d ℂ)) =
        Complex.exp (-((β : ℂ) * η)) • (1 : Matrix d d ℂ) := by
      rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, hexp1, mul_smul_comm, mul_one,
      trace_smul, smul_smul]
    congr 1
    have he : Complex.exp (-((β : ℂ) * η)) ≠ 0 := Complex.exp_ne_zero _
    rw [smul_eq_mul, mul_inv, mul_comm (Complex.exp _)⁻¹, mul_assoc, inv_mul_cancel₀ he, mul_one]
