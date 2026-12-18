-- Prove2me | solution 1 for AgainstProb.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:54:29.239852+00:00
-- url     : https://prove2.me/submissions/6e2e9111-959d-4c9c-9603-974bfd501092

import Mathlib
import Definitions.hex_16.hex_f8.Def_AgainstProb_Haar

open scoped ENNReal ComplexOrder

open AgainstProb

namespace LemmaB4Aux

open Matrix

/-- The Euclidean norm of a complex vector. -/
noncomputable def nrm {ι : Type} [Fintype ι] (a : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖a i‖ ^ 2)

lemma nrm_nonneg {ι : Type} [Fintype ι] (a : ι → ℂ) : 0 ≤ nrm a := Real.sqrt_nonneg _

lemma nrm_sq {ι : Type} [Fintype ι] (a : ι → ℂ) : nrm a ^ 2 = ∑ i, ‖a i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))

lemma dot_self {ι : Type} [Fintype ι] (a : ι → ℂ) :
    star a ⬝ᵥ a = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.star_def, Complex.conj_mul']

/-- Cauchy–Schwarz for the standard inner product. -/
lemma cs {ι : Type} [Fintype ι] (a b : ι → ℂ) : ‖star a ⬝ᵥ b‖ ≤ nrm a * nrm b := by
  calc ‖star a ⬝ᵥ b‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
        simp only [dotProduct, Pi.star_apply]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_mul, norm_star]
    _ ≤ nrm a * nrm b := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma frob_nonneg {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : 0 ≤ frob X := Real.sqrt_nonneg _

lemma mulVec_nrm_le {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    nrm (X *ᵥ v) ≤ frob X * nrm v := by
  have h1 : ∀ i, ‖(X *ᵥ v) i‖ ^ 2 ≤ (∑ j, ‖X i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
    intro i
    have h : ‖(X *ᵥ v) i‖ ≤ Real.sqrt (∑ j, ‖X i j‖ ^ 2) * nrm v := by
      calc ‖(X *ᵥ v) i‖ ≤ ∑ j, ‖X i j‖ * ‖v j‖ := by
            simp only [mulVec, dotProduct]
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [norm_mul]
        _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    calc ‖(X *ᵥ v) i‖ ^ 2 ≤ (Real.sqrt (∑ j, ‖X i j‖ ^ 2) * nrm v) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = (∑ j, ‖X i j‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => by positivity)), nrm_sq]
  have h2 : nrm (X *ᵥ v) ^ 2 ≤ (frob X * nrm v) ^ 2 := by
    rw [nrm_sq, mul_pow, frob, Real.sq_sqrt (by positivity), nrm_sq, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => h1 i)
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (mul_nonneg (frob_nonneg X) (nrm_nonneg v))
    (by norm_num)).1 h2

lemma frob_conjTranspose {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : frob Xᴴ = frob X := by
  unfold frob
  congr 1
  simp only [conjTranspose_apply, norm_star]
  exact Finset.sum_comm

lemma nrm_unitary {d : ℕ} (U : Ud d) (ψ : Fin d → ℂ) :
    nrm ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ ψ) = nrm ψ := by
  have hU : (U : Matrix (Fin d) (Fin d) ℂ) * star (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 U.2
  have h : star ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ ψ) ⬝ᵥ ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ *ᵥ ψ) =
      star ψ ⬝ᵥ ψ := by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul,
      ← star_eq_conjTranspose, hU, vecMul_one]
  rw [dot_self, dot_self] at h
  have h' := Complex.ofReal_injective h
  unfold nrm; rw [h']

lemma psd_factor {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) :
    ∃ (m : ℕ) (B : Matrix (Fin m) (Fin d) ℂ), ρ = Bᴴ * B := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hρ
  refine ⟨m, Matrix.of fun i x => star (v i x), ?_⟩
  rw [hv]; ext x y
  simp only [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply,
    Matrix.of_apply, Pi.star_apply, star_star]

lemma form_eq {d m : ℕ} (B : Matrix (Fin m) (Fin d) ℂ) (a b : Fin d → ℂ) :
    star a ⬝ᵥ ((Bᴴ * B) *ᵥ b) = star (B *ᵥ a) ⬝ᵥ (B *ᵥ b) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

lemma rayleigh_bdd {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    BddAbove (Set.range fun x : {x : Fin d → ℂ // AgainstProb.IsUnitVec x} =>
      (star x.1 ⬝ᵥ ρ *ᵥ x.1).re) := by
  refine ⟨frob ρ, ?_⟩
  rintro r ⟨x, rfl⟩
  have hx : nrm x.1 = 1 := by
    unfold nrm; rw [x.2, Real.sqrt_one]
  calc (star x.1 ⬝ᵥ ρ *ᵥ x.1).re ≤ ‖star x.1 ⬝ᵥ ρ *ᵥ x.1‖ := Complex.re_le_norm _
    _ ≤ nrm x.1 * nrm (ρ *ᵥ x.1) := cs _ _
    _ ≤ nrm x.1 * (frob ρ * nrm x.1) :=
        mul_le_mul_of_nonneg_left (mulVec_nrm_le ρ x.1) (nrm_nonneg _)
    _ = frob ρ := by rw [hx]; ring

lemma rayleigh_le {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℂ) :
    (star a ⬝ᵥ (ρ *ᵥ a)).re ≤ lamMax ρ * nrm a ^ 2 := by
  rcases (nrm_nonneg a).lt_or_eq with hpos | hzero
  · set c : ℝ := (nrm a)⁻¹ with hc
    set x : Fin d → ℂ := (c : ℂ) • a with hx
    have hux : AgainstProb.IsUnitVec x := by
      unfold AgainstProb.IsUnitVec
      have : ∀ i, ‖x i‖ ^ 2 = c ^ 2 * ‖a i‖ ^ 2 := by
        intro i
        simp only [hx, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [mul_pow, sq_abs]
      simp_rw [this]
      rw [← Finset.mul_sum, ← nrm_sq, hc, inv_pow, inv_mul_cancel₀ (by positivity)]
    have hle := le_ciSup (rayleigh_bdd ρ) ⟨x, hux⟩
    have hform : star x ⬝ᵥ (ρ *ᵥ x) = ((c ^ 2 : ℝ) : ℂ) * (star a ⬝ᵥ (ρ *ᵥ a)) := by
      simp only [hx, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hle' : (star x ⬝ᵥ (ρ *ᵥ x)).re ≤ lamMax ρ := hle
    rw [hform, Complex.re_ofReal_mul] at hle'
    have hc2 : c ^ 2 * nrm a ^ 2 = 1 := by
      rw [hc, inv_pow, inv_mul_cancel₀ (by positivity)]
    have hna : 0 < nrm a ^ 2 := by positivity
    calc (star a ⬝ᵥ (ρ *ᵥ a)).re = (c ^ 2 * (star a ⬝ᵥ (ρ *ᵥ a)).re) * nrm a ^ 2 := by
          linear_combination (-(star a ⬝ᵥ (ρ *ᵥ a)).re) * hc2
      _ ≤ lamMax ρ * nrm a ^ 2 := mul_le_mul_of_nonneg_right hle' hna.le
  · have ha : a = 0 := by
      have h0 : ∑ i, ‖a i‖ ^ 2 = 0 := by rw [← nrm_sq, ← hzero]; ring
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h0 i
        (Finset.mem_univ i)
      simpa using this
    subst ha
    simp [nrm]

lemma lamMax_nonneg {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) : 0 ≤ lamMax ρ := by
  apply Real.iSup_nonneg
  intro x
  exact (Complex.nonneg_iff.1 (hρ.dotProduct_mulVec_nonneg x.1)).1

lemma form_bound {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef) (a b : Fin d → ℂ) :
    ‖star a ⬝ᵥ (ρ *ᵥ b)‖ ≤ lamMax ρ * nrm a * nrm b := by
  have hlm0' := lamMax_nonneg ρ hρ
  obtain ⟨m, B, hB⟩ := psd_factor ρ hρ
  have ha : nrm (B *ᵥ a) ^ 2 ≤ lamMax ρ * nrm a ^ 2 := by
    have := rayleigh_le ρ a
    rw [hB, form_eq, dot_self, Complex.ofReal_re, ← nrm_sq, ← hB] at this
    exact this
  have hb : nrm (B *ᵥ b) ^ 2 ≤ lamMax ρ * nrm b ^ 2 := by
    have := rayleigh_le ρ b
    rw [hB, form_eq, dot_self, Complex.ofReal_re, ← nrm_sq, ← hB] at this
    exact this
  have hab : star a ⬝ᵥ (ρ *ᵥ b) = star (B *ᵥ a) ⬝ᵥ (B *ᵥ b) := by rw [hB, form_eq]
  rw [hab]
  have h1 := cs (B *ᵥ a) (B *ᵥ b)
  have h2 : (nrm (B *ᵥ a) * nrm (B *ᵥ b)) ^ 2 ≤ (lamMax ρ * nrm a * nrm b) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow]
    calc nrm (B *ᵥ a) ^ 2 * nrm (B *ᵥ b) ^ 2 ≤ (lamMax ρ * nrm a ^ 2) * (lamMax ρ * nrm b ^ 2) :=
          mul_le_mul ha hb (by positivity) (by positivity)
      _ = lamMax ρ ^ 2 * nrm a ^ 2 * nrm b ^ 2 := by ring
  have h3 : nrm (B *ᵥ a) * nrm (B *ᵥ b) ≤ lamMax ρ * nrm a * nrm b :=
    (pow_le_pow_iff_left₀ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
      (mul_nonneg (mul_nonneg hlm0' (nrm_nonneg _)) (nrm_nonneg _)) (by norm_num)).1 h2
  exact h1.trans h3

lemma lamMax_pos {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ) :
    0 < lamMax ρ := by
  have htr : ∑ i, (ρ i i).re = 1 := by
    have := congrArg Complex.re hρ.2
    simpa [Matrix.trace] using this
  obtain ⟨i, hi⟩ : ∃ i, 0 < (ρ i i).re := by
    by_contra h
    push Not at h
    have : ∑ i, (ρ i i).re ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith
  have hu : AgainstProb.IsUnitVec (Pi.single i (1 : ℂ) : Fin d → ℂ) := by
    unfold AgainstProb.IsUnitVec
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hle := le_ciSup (rayleigh_bdd ρ) ⟨_, hu⟩
  have hval : (star (Pi.single i (1 : ℂ) : Fin d → ℂ) ⬝ᵥ ρ *ᵥ (Pi.single i (1 : ℂ))).re =
      (ρ i i).re := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have : (ρ i i).re ≤ lamMax ρ := by
    rw [← hval]; exact hle
  linarith

end LemmaB4Aux

open LemmaB4Aux Matrix

theorem solution (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) (U U' : Ud d) :
    |Dfun ρ ψ U - Dfun ρ ψ U'| ≤
      (2 : ℝ) ^ (-Hmin ρ + 3 / 2) *
        frob ((U : Matrix (Fin d) (Fin d) ℂ) - (U' : Matrix (Fin d) (Fin d) ℂ)) := by
  set Um := (U : Matrix (Fin d) (Fin d) ℂ) with hUm
  set Vm := (U' : Matrix (Fin d) (Fin d) ℂ) with hVm
  have hq : ∀ W : Matrix (Fin d) (Fin d) ℂ, star ψ ⬝ᵥ ((W * ρ * star W) *ᵥ ψ) =
      star (Wᴴ *ᵥ ψ) ⬝ᵥ (ρ *ᵥ (Wᴴ *ᵥ ψ)) := by
    intro W
    rw [star_eq_conjTranspose, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
      conjTranspose_conjTranspose]
  set u := Umᴴ *ᵥ ψ with hu
  set u' := Vmᴴ *ᵥ ψ with hu'
  have hψn : nrm ψ = 1 := by unfold nrm; rw [hψ, Real.sqrt_one]
  have hun : nrm u = 1 := by rw [hu, nrm_unitary U ψ, hψn]
  have hun' : nrm u' = 1 := by rw [hu', nrm_unitary U' ψ, hψn]
  have hdiff : u - u' = (Um - Vm)ᴴ *ᵥ ψ := by
    rw [hu, hu', conjTranspose_sub, sub_mulVec]
  have hdn : nrm (u - u') ≤ frob (Um - Vm) := by
    rw [hdiff]
    calc nrm ((Um - Vm)ᴴ *ᵥ ψ) ≤ frob (Um - Vm)ᴴ * nrm ψ := mulVec_nrm_le _ _
      _ = frob (Um - Vm) := by rw [frob_conjTranspose, hψn, mul_one]
  have hρ0 := hρ.1
  set lm := lamMax ρ with hlm
  have hlm0 : 0 < lm := lamMax_pos ρ hρ
  -- the difference of the two quadratic forms
  have hsplit : star u ⬝ᵥ (ρ *ᵥ u) - star u' ⬝ᵥ (ρ *ᵥ u') =
      star (u - u') ⬝ᵥ (ρ *ᵥ u) + star u' ⬝ᵥ (ρ *ᵥ (u - u')) := by
    rw [star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]; ring
  have hbound : ‖star u ⬝ᵥ (ρ *ᵥ u) - star u' ⬝ᵥ (ρ *ᵥ u')‖ ≤ 2 * lm * frob (Um - Vm) := by
    rw [hsplit]
    calc ‖star (u - u') ⬝ᵥ (ρ *ᵥ u) + star u' ⬝ᵥ (ρ *ᵥ (u - u'))‖
        ≤ ‖star (u - u') ⬝ᵥ (ρ *ᵥ u)‖ + ‖star u' ⬝ᵥ (ρ *ᵥ (u - u'))‖ := norm_add_le _ _
      _ ≤ lm * nrm (u - u') * nrm u + lm * nrm u' * nrm (u - u') :=
          add_le_add (form_bound ρ hρ0 _ _) (form_bound ρ hρ0 _ _)
      _ = 2 * lm * nrm (u - u') := by rw [hun, hun']; ring
      _ ≤ 2 * lm * frob (Um - Vm) := mul_le_mul_of_nonneg_left hdn (by positivity)
  have hD : |Dfun ρ ψ U - Dfun ρ ψ U'| ≤ 2 * lm * frob (Um - Vm) := by
    unfold Dfun
    rw [← hUm, ← hVm, hq Um, hq Vm, ← hu, ← hu']
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    exact hbound
  have hpow : (2 : ℝ) ^ (-Hmin ρ + 3 / 2) = lm * (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    unfold Hmin
    rw [neg_neg, Real.rpow_add (by norm_num), ← hlm,
      Real.rpow_logb (by norm_num) (by norm_num) hlm0]
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [hpow]
  refine hD.trans ?_
  have hf := frob_nonneg (Um - Vm)
  calc 2 * lm * frob (Um - Vm) ≤ (lm * (2 : ℝ) ^ ((3 : ℝ) / 2)) * frob (Um - Vm) := by
        apply mul_le_mul_of_nonneg_right _ hf
        nlinarith
    _ = _ := rfl
