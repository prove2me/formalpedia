-- Prove2me | solution 1 for OnlineShadow.LogRate.corollary_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:47:07.405803+00:00
-- url     : https://prove2.me/submissions/455d6ed5-f067-4289-b5b8-af3fb795297d

import Mathlib
import Definitions.hex_74.hex_4f.Def_ShadowTomography_UpperBound_IsEffect
import Definitions.hex_34.hex_97.Def_OnlineShadow_LogRate_Xbar
import Definitions.hex_cc.hex_1d.Def_OnlineShadow_LogRate_numberOp
import Definitions.hex_d9.hex_b2.Def_OnlineShadow_LogRate_liftObs
import Definitions.hex_cf.hex_ae.Def_OnlineShadow_LogRate_measChannel
import Definitions.hex_ec.hex_2c.Def_OnlineShadow_LogRate_energy
import Definitions.hex_3c.hex_0b.Def_OnlineShadow_LogRate_logistic
import Theorems.hex_9c.hex_f2.Thm_OnlineShadow_LogRate_lemma_4_8
import Theorems.hex_c3.hex_1b.Thm_OnlineShadow_LogRate_eq_8
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

set_option autoImplicit false

open PlanckThermal

namespace ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `U diag(f) U†`. -/
noncomputable def cd (U : Matrix d d ℂ) (f : d → ℂ) : Matrix d d ℂ := U * diagonal f * Uᴴ

lemma unitary_mul_conj {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma conj_mul_unitary {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma cd_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f g : d → ℂ) :
    cd U f * cd U g = cd U (fun i => f i * g i) := by
  unfold cd
  calc U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ)
      = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f i * g i) * Uᴴ := by
        rw [conj_mul_unitary hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal f),
          diagonal_mul_diagonal]

lemma cd_add (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f + cd U g = cd U (fun i => f i + g i) := by
  unfold cd
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma cd_sub (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f - cd U g = cd U (fun i => f i - g i) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma cd_smul (U : Matrix d d ℂ) (c : ℂ) (f : d → ℂ) :
    c • cd U f = cd U (fun i => c * f i) := by
  unfold cd
  have h : diagonal (fun i => c * f i) = c • diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

lemma cd_neg (U : Matrix d d ℂ) (f : d → ℂ) : -cd U f = cd U (fun i => -f i) := by
  unfold cd
  have h : diagonal (fun i => -f i) = -diagonal f := by
    rw [← diagonal_neg]
  rw [h, Matrix.mul_neg, Matrix.neg_mul]

lemma cd_conjTranspose (U : Matrix d d ℂ) (f : d → ℂ) :
    (cd U f)ᴴ = cd U (fun i => star (f i)) := by
  unfold cd
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma cd_trace {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    (cd U f).trace = ∑ i, f i := by
  unfold cd
  rw [Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul, trace_diagonal]

lemma cd_exp {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    NormedSpace.exp (cd U f) = cd U (fun i => Complex.exp (f i)) := by
  unfold cd
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (unitary_mul_conj hU)
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, unitary_mul_conj hU, conj_mul_unitary hU⟩, rfl⟩
  rw [← hinv, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, Pi.exp_def]
  congr 2
  ext i
  rw [Complex.exp_eq_exp_ℂ]

lemma gibbs_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (β : ℝ) (g : d → ℝ) :
    gibbs β (cd U (fun i => (g i : ℂ))) =
      cd U (fun i => ((Real.exp (-β * g i) / ∑ j, Real.exp (-β * g j) : ℝ) : ℂ)) := by
  unfold gibbs
  have h1 : -((β : ℂ) • cd U (fun i => (g i : ℂ))) = cd U (fun i => ((-β * g i : ℝ) : ℂ)) := by
    rw [cd_smul, cd_neg]
    congr 1
    ext i
    push_cast
    ring
  rw [h1, cd_exp hU, cd_trace hU, cd_smul]
  congr 1
  ext i
  push_cast
  rw [div_eq_inv_mul]

lemma cd_nonneg (U : Matrix d d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ cd U (fun i => (g i : ℂ)) := by
  rw [Matrix.nonneg_iff_posSemidef]
  unfold cd
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hg i

lemma cd_sqrt {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    CFC.sqrt (cd U (fun i => (g i : ℂ))) = cd U (fun i => ((Real.sqrt (g i) : ℝ) : ℂ)) := by
  apply CFC.sqrt_unique
  · rw [cd_mul hU]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg i)]
  · exact cd_nonneg U _ (fun i => Real.sqrt_nonneg _)

lemma traceNorm_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    WildeQIT.traceNorm (cd U (fun i => (g i : ℂ))) = ∑ i, g i := by
  unfold WildeQIT.traceNorm
  rw [cd_conjTranspose, cd_mul hU]
  have h : (fun i => star ((g i : ℂ)) * (g i : ℂ)) = fun i => ((g i * g i : ℝ) : ℂ) := by
    ext i
    simp
  rw [h, cd_sqrt hU _ (fun i => mul_self_nonneg _), cd_trace hU]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, Real.sqrt_mul_self (hg i)]

lemma cd_isHermitian (U : Matrix d d ℂ) (g : d → ℝ) : (cd U (fun i => (g i : ℂ))).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [cd_conjTranspose]
  congr 1
  ext i
  simp

lemma rayleigh_cd (U : Matrix d d ℂ) (g : d → ℝ) (v : d → ℂ) :
    (star v ⬝ᵥ (cd U (fun i => (g i : ℂ)) *ᵥ v)).re = ∑ i, g i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  unfold cd
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma cd_one (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) :
    cd U (fun _ => ((1 : ℝ) : ℂ)) = 1 := by
  unfold cd
  simp only [Complex.ofReal_one]
  rw [show (diagonal fun _ : d => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, unitary_mul_conj hU]

lemma unit_sum (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (v : d → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 = 1 := by
  have h := rayleigh_cd U (fun _ => 1) v
  rw [cd_one U hU, Matrix.one_mulVec, hv] at h
  simpa using h.symm

/-- The `i`-th column of `U`. -/
lemma col_props (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 ∧
      Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  refine ⟨?_, h2⟩
  rw [Matrix.dotProduct_mulVec]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [h]
  simp [dotProduct, Pi.single_apply]

lemma rayleigh_col (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (i : d) :
    g i ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
  obtain ⟨h1, h2⟩ := col_props U hU i
  refine ⟨U *ᵥ Pi.single i 1, h1, ?_⟩
  rw [rayleigh_cd, h2]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma seminorm_ind (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (I₁ : Finset d)
    (hI₁ : I₁.Nonempty) (hI₀ : I₁ᶜ.Nonempty) (c : ℝ) :
    specSeminorm (cd U (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ))) = |c| := by
  obtain ⟨g, hg⟩ : ∃ g : d → ℝ, g = fun i => if i ∈ I₁ then c else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ)) = fun i => (g i : ℂ) by rw [hg]]
  have hval : ∀ r ∈ rayleighSet (cd U (fun i => (g i : ℂ))),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = c * t := by
    rintro r ⟨v, hv, rfl⟩
    refine ⟨∑ i, (if i ∈ I₁ then 1 else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    · calc ∑ i, (if i ∈ I₁ then (1 : ℝ) else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2
            ≤ ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : i ∈ I₁
              · rw [if_pos hi, one_mul]
              · rw [if_neg hi, zero_mul]; positivity
        _ = 1 := unit_sum U hU v hv
    · rw [rayleigh_cd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg]
      beta_reduce
      split_ifs <;> ring
  obtain ⟨i₁, hi₁⟩ := hI₁
  obtain ⟨i₀, hi₀⟩ := hI₀
  have hm1 : c ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₁
    simpa [hg, hi₁] using this
  have hm0 : (0 : ℝ) ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₀
    have hi₀' : i₀ ∉ I₁ := Finset.mem_compl.mp hi₀
    simpa [hg, hi₀'] using this
  unfold specSeminorm lamMax lamMin
  rcases le_total 0 c with hc | hc
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      positivity
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonneg hc, sub_zero]
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonpos hc, zero_sub]


lemma cd_apply (U : Matrix d d ℂ) (f : d → ℂ) (i j : d) :
    cd U f i j = ∑ k, U i k * f k * star (U j k) := by
  unfold cd
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma cd_const {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (c : ℂ) :
    cd U (fun _ => c) = c • (1 : Matrix d d ℂ) := by
  unfold cd
  rw [show (diagonal fun _ : d => c) = c • (1 : Matrix d d ℂ) by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h, h]]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, unitary_mul_conj hU]

lemma cd_pow {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) (n : ℕ) :
    cd U f ^ n = cd U (fun i => f i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [cd_const hU, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, cd_mul hU]
    simp only [← pow_succ]

lemma aeval_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (q : Polynomial ℝ) :
    Polynomial.aeval (cd U (fun i => (p i : ℂ))) q = cd U (fun i => ((q.eval (p i) : ℝ) : ℂ)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    simp only [Polynomial.eval_C]
    rw [cd_const hU]
    rw [show (a • (1 : Matrix d d ℂ)) = ((a : ℂ) • (1 : Matrix d d ℂ)) from by
      rw [← Complex.coe_smul]]
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, h₁, h₂, cd_add]
    congr 1
    ext i
    simp
  | monomial n a _ =>
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, cd_pow hU,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul,
      show (a • cd U fun i => (p i : ℂ) ^ (n + 1)) = ((a : ℂ) • cd U fun i => (p i : ℂ) ^ (n + 1))
        from by rw [← Complex.coe_smul], cd_smul]
    congr 1
    ext i
    simp

lemma spectrum_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) :
    spectrum ℝ (cd U (fun i => (p i : ℂ))) ⊆ Set.range p := by
  intro x hx
  have hx' : (algebraMap ℝ ℂ x) ∈ spectrum ℂ (cd U (fun i => (p i : ℂ))) :=
    (spectrum.algebraMap_mem_iff ℂ).mpr hx
  have hconj : spectrum ℂ (cd U (fun i => (p i : ℂ))) =
      spectrum ℂ (diagonal (fun i => (p i : ℂ))) := by
    unfold cd
    have := Unitary.spectrum_star_right_conjugate (R := ℂ)
      (a := diagonal (fun i => (p i : ℂ))) (U := ⟨U, hU⟩)
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hconj, spectrum_diagonal] at hx'
  obtain ⟨i, hi⟩ := hx'
  refine ⟨i, ?_⟩
  have : ((p i : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by simpa using hi
  exact_mod_cast this

lemma cfc_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (f : ℝ → ℝ) :
    cfc f (cd U (fun i => (p i : ℂ))) = cd U (fun i => ((f (p i) : ℝ) : ℂ)) := by
  have hA : IsSelfAdjoint (cd U (fun i => (p i : ℂ))) := cd_isHermitian U p
  let S : Finset ℝ := Finset.univ.image p
  let q : Polynomial ℝ := Lagrange.interpolate S id f
  have hq : ∀ x ∈ S, q.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (r := f) (Set.injOn_id _) hx
  have hcong : (spectrum ℝ (cd U (fun i => (p i : ℂ)))).EqOn f q.eval := by
    intro x hx
    obtain ⟨i, rfl⟩ := spectrum_cd hU p hx
    exact (hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))).symm
  rw [cfc_congr hcong, cfc_polynomial q _ hA, aeval_cd hU]
  congr 1
  ext i
  rw [hq (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))]

lemma cd_posDef {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i) :
    (cd U (fun i => (p i : ℂ))).PosDef := by
  unfold cd
  have h := Matrix.PosDef.conjTranspose_mul_mul_same (B := Uᴴ)
    (A := diagonal (fun i => (p i : ℂ)))
    (Matrix.posDef_diagonal_iff.mpr (fun i => by exact_mod_cast hp i))
    (by
      intro x y hxy
      have := congrArg (fun v => U *ᵥ v) hxy
      simpa [Matrix.mulVec_mulVec, unitary_mul_conj hU] using this)
  simpa [conjTranspose_conjTranspose] using h

lemma cd_quad_col {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (cd U g *ᵥ (U *ᵥ Pi.single i 1)) = g i := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  have hv : cd U g *ᵥ (U *ᵥ Pi.single i 1) = U *ᵥ (diagonal g *ᵥ Pi.single i 1) := by
    unfold cd
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [hv, Matrix.dotProduct_mulVec, h]
  simp [dotProduct, Pi.single_apply, mulVec_diagonal]


end ChiAux

namespace L35Aux

open OptimalSpectrum.Entangled ChiAux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

lemma kron_mul (H H' : Fin n → Matrix ι ι ℂ) :
    kronFamily H * kronFamily H' = kronFamily (fun i => H i * H' i) := by
  ext x y
  simp only [kronFamily, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma kron_conjTranspose (H : Fin n → Matrix ι ι ℂ) :
    (kronFamily H)ᴴ = kronFamily (fun i => (H i)ᴴ) := by
  ext x y
  simp only [kronFamily, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

lemma kron_one : kronFamily (fun _ : Fin n => (1 : Matrix ι ι ℂ)) = 1 := by
  ext x y
  simp only [kronFamily, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hcon; push Not at hcon; exact h (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma copyOp_mul (j : Fin n) (M M' : Matrix ι ι ℂ) :
    copyOp j M * copyOp j M' = copyOp j (M * M') := by
  unfold copyOp
  rw [kron_mul]
  congr 1
  funext i
  split_ifs <;> simp

lemma copyOp_comm (j k : Fin n) (hjk : j ≠ k) (M M' : Matrix ι ι ℂ) :
    copyOp j M * copyOp k M' = copyOp k M' * copyOp j M := by
  unfold copyOp
  rw [kron_mul, kron_mul]
  congr 1
  funext i
  by_cases hj : i = j
  · subst hj; simp [hjk]
  · by_cases hk : i = k
    · subst hk; simp [hj]
    · simp [hj, hk]

lemma copyOp_conjTranspose (j : Fin n) (M : Matrix ι ι ℂ) :
    (copyOp j M)ᴴ = copyOp j Mᴴ := by
  unfold copyOp
  rw [kron_conjTranspose]
  congr 1
  funext i
  split_ifs <;> simp

lemma copyOp_one (j : Fin n) : copyOp j (1 : Matrix ι ι ℂ) = 1 := by
  unfold copyOp
  rw [← kron_one]
  congr 1
  funext i
  split_ifs <;> rfl

lemma copyOp_apply (j : Fin n) (M : Matrix ι ι ℂ) (x y : Fin n → ι) :
    copyOp j M x y = M (x j) (y j) * ∏ i ∈ Finset.univ.erase j, (1 : Matrix ι ι ℂ) (x i) (y i) := by
  unfold copyOp kronFamily
  rw [Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [eq_self_iff_true, if_true]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [if_neg (Finset.ne_of_mem_erase hi)]

lemma copyOp_add (j : Fin n) (M M' : Matrix ι ι ℂ) :
    copyOp j (M + M') = copyOp j M + copyOp j M' := by
  ext x y; rw [Matrix.add_apply, copyOp_apply, copyOp_apply, copyOp_apply, Matrix.add_apply]; ring

lemma copyOp_sub (j : Fin n) (M M' : Matrix ι ι ℂ) :
    copyOp j (M - M') = copyOp j M - copyOp j M' := by
  ext x y; rw [Matrix.sub_apply, copyOp_apply, copyOp_apply, copyOp_apply, Matrix.sub_apply]; ring

lemma copyOp_smul (j : Fin n) (c : ℂ) (M : Matrix ι ι ℂ) :
    copyOp j (c • M) = c • copyOp j M := by
  ext x y; rw [Matrix.smul_apply, copyOp_apply, copyOp_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul]; ring

/-- `copyOp j M` is `M ⊗ 1` after splitting off slot `j`. -/
lemma copyOp_eq_submatrix (j : Fin n) (M : Matrix ι ι ℂ) :
    copyOp j M = (M ⊗ₖ (1 : Matrix ({i // i ≠ j} → ι) ({i // i ≠ j} → ι) ℂ)).submatrix
      (Equiv.piSplitAt j (fun _ => ι)) (Equiv.piSplitAt j (fun _ => ι)) := by
  ext x y
  rw [copyOp_apply, Matrix.submatrix_apply, Matrix.kronecker_apply]
  congr 1
  rw [Matrix.one_apply]
  by_cases h : ∀ i, i ≠ j → x i = y i
  · have e : (Equiv.piSplitAt j (fun _ => ι) x).2 = (Equiv.piSplitAt j (fun _ => ι) y).2 := by
      funext k
      exact h k.1 k.2
    rw [if_pos e]
    apply Finset.prod_eq_one
    intro i hi
    rw [Matrix.one_apply, if_pos (h i (Finset.ne_of_mem_erase hi))]
  · push Not at h
    obtain ⟨i, hij, hi⟩ := h
    have e : ¬ (Equiv.piSplitAt j (fun _ => ι) x).2 = (Equiv.piSplitAt j (fun _ => ι) y).2 := by
      intro e
      exact hi (congrFun e ⟨i, hij⟩)
    rw [if_neg e]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩) (by simp [hi])

lemma copyOp_posSemidef (j : Fin n) {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (copyOp j M).PosSemidef := by
  rw [copyOp_eq_submatrix]
  exact (posSemidef_submatrix_equiv _).mpr (hM.kronecker Matrix.PosSemidef.one)


/-! ### Norms of vectors -/

section Norms

variable {κ : Type} [Fintype κ]

/-- Euclidean norm of a vector. -/
noncomputable def nrm (w : κ → ℂ) : ℝ := ‖(WithLp.toLp 2 w : EuclideanSpace ℂ κ)‖

lemma nrm_sq (w : κ → ℂ) : nrm w ^ 2 = (star w ⬝ᵥ w).re := by
  unfold nrm
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

lemma nrm_nonneg (w : κ → ℂ) : 0 ≤ nrm w := norm_nonneg _

lemma nrm_add_le (u w : κ → ℂ) : nrm (u + w) ≤ nrm u + nrm w := by
  unfold nrm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma nrm_sum_le {J : Type} (s : Finset J) (w : J → κ → ℂ) :
    nrm (∑ j ∈ s, w j) ≤ ∑ j ∈ s, nrm (w j) := by
  unfold nrm
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma nrm_smul (c : ℂ) (w : κ → ℂ) : nrm (c • w) = ‖c‖ * nrm w := by
  unfold nrm
  rw [WithLp.toLp_smul, norm_smul]

lemma dot_self_eq (w : κ → ℂ) : star w ⬝ᵥ w = ((nrm w ^ 2 : ℝ) : ℂ) := by
  rw [nrm_sq]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    simp only [dotProduct, Pi.star_apply, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp

end Norms

/-- A contraction acting on one slot is a contraction. -/
lemma copyOp_contr (j : Fin n) {X : Matrix ι ι ℂ} (hX : (1 - Xᴴ * X).PosSemidef)
    (v : (Fin n → ι) → ℂ) : nrm (copyOp j X *ᵥ v) ≤ nrm v := by
  have h1 := (copyOp_posSemidef j hX).dotProduct_mulVec_nonneg v
  rw [copyOp_sub, copyOp_one, ← copyOp_mul, ← copyOp_conjTranspose, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, dot_self_eq, dot_self_eq] at h1
  have h2 : nrm (copyOp j X *ᵥ v) ^ 2 ≤ nrm v ^ 2 := by
    have := (Complex.nonneg_iff.mp h1).1
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at this
    linarith
  exact (pow_le_pow_iff_left₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).mp h2


lemma cs {κ' : Type} [Fintype κ'] (u v : κ' → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ κ')‖ ^ 2 = (star u ⬝ᵥ u).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ')‖ ^ 2 = (star v ⬝ᵥ v).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  rw [← hu, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma herm_quad_real {κ : Type} [Fintype κ] {M : Matrix κ κ ℂ} (hM : M.IsHermitian)
    (v : κ → ℂ) : star v ⬝ᵥ (M *ᵥ v) = (((star v ⬝ᵥ (M *ᵥ v)).re : ℝ) : ℂ) := by
  have h : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun hM i) j
    rw [Matrix.conjTranspose_apply] at this
    rw [this]; ring
  rw [Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

/-! ### The one-slot operators -/

section Single

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `|ψ⟩⟨ψ|`. -/
def projM (ψ : κ → ℂ) : Matrix κ κ ℂ := fun x y => ψ x * star (ψ y)

lemma projM_mulVec (ψ v : κ → ℂ) : projM ψ *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
  ext x
  simp only [projM, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

lemma projM_conjTranspose (ψ : κ → ℂ) : (projM ψ)ᴴ = projM ψ := by
  ext x y
  simp [projM, Matrix.conjTranspose_apply, mul_comm]

lemma projM_mul_self (ψ : κ → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : projM ψ * projM ψ = projM ψ := by
  ext x y
  simp only [projM, Matrix.mul_apply]
  have : ∑ z, ψ x * star (ψ z) * (ψ z * star (ψ y)) = ψ x * star (ψ y) * (star ψ ⬝ᵥ ψ) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [this, hψ, mul_one]

lemma projM_psd (ψ : κ → ℂ) : (projM ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact projM_conjTranspose ψ
  · intro v
    rw [projM_mulVec, dotProduct_smul, smul_eq_mul]
    have : star v ⬝ᵥ ψ = star (star ψ ⬝ᵥ v) := by
      rw [Matrix.star_dotProduct]
    rw [this, Complex.star_def, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _

lemma compl_psd (ψ : κ → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - projM ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, projM_conjTranspose]
  · intro v
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, projM_mulVec, dotProduct_smul,
      smul_eq_mul]
    have h1 : star v ⬝ᵥ ψ = star (star ψ ⬝ᵥ v) := by
      rw [Matrix.star_dotProduct]
    rw [h1, Complex.star_def, Complex.mul_conj, dot_self_eq]
    have hcs := cs ψ v
    rw [hψ, Complex.one_re, one_mul, ← nrm_sq] at hcs
    rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_sub]
    exact_mod_cast sub_nonneg.mpr hcs

end Single


lemma projM_sandwich {κ : Type} [Fintype κ] (ψ : κ → ℂ) (M : Matrix κ κ ℂ) :
    projM ψ * M * projM ψ = (star ψ ⬝ᵥ (M *ᵥ ψ)) • projM ψ := by
  ext x y
  simp only [projM, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
    Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  ring

section Bop

variable {d r : ℕ}

/-- `A ⊗ 1_R`. -/
abbrev Aop (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)

lemma Aop_psd {A : Matrix (Fin d) (Fin d) ℂ} (hA : ShadowTomography.UpperBound.IsEffect A) :
    (Aop (r := r) A).PosSemidef :=
  hA.1.kronecker Matrix.PosSemidef.one

lemma Aop_compl_psd {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : ShadowTomography.UpperBound.IsEffect A) : (1 - Aop (r := r) A).PosSemidef := by
  have := hA.2.kronecker (Matrix.PosSemidef.one : (1 : Matrix (Fin r) (Fin r) ℂ).PosSemidef)
  have e : (1 - A) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) = 1 - Aop (r := r) A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.kronecker_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]
  rw [← e]
  exact this

lemma quad_Aop (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) :
    star ψ ⬝ᵥ (Aop A *ᵥ ψ) = (A * OnlineShadow.LogRate.marginal ψ).trace := by
  simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    OnlineShadow.LogRate.marginal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  ring


lemma Aop_herm (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A) :
    (Aop (r := r) A).IsHermitian := (Aop_psd hA).1

/-- `μ = Re Tr(Aρ)`. -/
noncomputable def mu (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) : ℝ :=
  ((A * OnlineShadow.LogRate.marginal ψ).trace).re

lemma quad_Aop_mu (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) : star ψ ⬝ᵥ (Aop A *ᵥ ψ) = ((mu A ψ : ℝ) : ℂ) := by
  rw [herm_quad_real (Aop_herm A hA) ψ, quad_Aop]
  rfl

lemma mu_nonneg (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) : 0 ≤ mu A ψ := by
  have h := (Aop_psd (r := r) hA).dotProduct_mulVec_nonneg ψ
  rw [quad_Aop_mu A hA] at h
  exact_mod_cast h

lemma mu_le_one (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : mu A ψ ≤ 1 := by
  have h := (Aop_compl_psd (r := r) hA).dotProduct_mulVec_nonneg ψ
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, quad_Aop_mu A hA, hψ] at h
  have := (Complex.nonneg_iff.mp h).1
  simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
  linarith

/-- `B = A ⊗ 1 − μ`. -/
noncomputable def Bm (A : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d × Fin r → ℂ) :
    Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  Aop A - ((mu A ψ : ℝ) : ℂ) • 1

lemma Bm_herm (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) : (Bm A ψ).IsHermitian := by
  unfold Bm
  refine (Aop_herm A hA).sub ?_
  rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal]

lemma Bm_contr (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    (1 - (Bm A ψ)ᴴ * Bm A ψ).PosSemidef := by
  have hH := Aop_herm (r := r) A hA
  obtain ⟨W, hW, a, ha⟩ : ∃ W : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ,
      W ∈ unitaryGroup (Fin d × Fin r) ℂ ∧ ∃ a : Fin d × Fin r → ℝ,
      Aop (r := r) A = cd W (fun k => (a k : ℂ)) := by
    refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have ha0 : ∀ k, 0 ≤ a k := by
    intro k
    have h1 := (Aop_psd (r := r) hA).dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, cd_quad_col hW] at h1
    exact_mod_cast h1
  have ha1 : ∀ k, a k ≤ 1 := by
    intro k
    have h1 := (Aop_compl_psd (r := r) hA).dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, ← cd_one W hW, cd_sub, cd_quad_col hW] at h1
    have := (Complex.nonneg_iff.mp h1).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
    linarith
  have hμ0 := mu_nonneg A hA ψ
  have hμ1 := mu_le_one A hA ψ hψ
  have hB : Bm A ψ = cd W (fun k => ((a k - mu A ψ : ℝ) : ℂ)) := by
    unfold Bm
    rw [ha, ← cd_const hW, cd_sub]
    congr 1
    funext k
    push_cast
    ring
  rw [(Bm_herm A hA ψ).eq, hB, cd_mul hW, ← cd_one W hW, cd_sub]
  rw [← Matrix.nonneg_iff_posSemidef]
  have := cd_nonneg W (fun k => 1 - (a k - mu A ψ) ^ 2) (fun k => by
    have h1 := ha0 k; have h2 := ha1 k
    nlinarith)
  convert this using 2
  funext k
  push_cast
  ring

lemma PBP_zero (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    projM ψ * Bm A ψ * projM ψ = 0 := by
  rw [projM_sandwich]
  have : star ψ ⬝ᵥ (Bm A ψ *ᵥ ψ) = 0 := by
    unfold Bm
    rw [Matrix.sub_mulVec, dotProduct_sub, quad_Aop_mu A hA, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, hψ, smul_eq_mul, mul_one, sub_self]
  rw [this, zero_smul]

lemma B_decomp (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (ψ : Fin d × Fin r → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    Bm A ψ = (1 - projM ψ) * Bm A ψ * projM ψ + Bm A ψ * (1 - projM ψ) := by
  have h := PBP_zero A hA ψ hψ
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, h, sub_zero, Matrix.mul_sub, Matrix.mul_one]
  abel

end Bop


/-! ### The abstract estimate -/

section Abstract

variable {κ : Type} [Fintype κ]

lemma dot_mulVec_conj (M : Matrix κ κ ℂ) (u w : κ → ℂ) :
    star (M *ᵥ u) ⬝ᵥ w = star u ⬝ᵥ (Mᴴ *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

lemma sum_cs (m : ℕ) (f : Fin m → ℝ) : (∑ j, f j) ^ 2 ≤ m * ∑ j, f j ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  linarith

lemma abstract_bound (m : ℕ) (X R Qo : Fin m → Matrix κ κ ℂ)
    (h1 : ∀ j v, nrm (X j *ᵥ v) ≤ nrm v)
    (h2 : ∀ j v, nrm ((X j)ᴴ *ᵥ v) ≤ nrm (Qo j *ᵥ v))
    (h3 : ∀ j v, nrm (R j *ᵥ v) ≤ nrm (Qo j *ᵥ v))
    (h4 : ∀ j k, j ≠ k → (X j)ᴴ * X k = X k * (X j)ᴴ) (v : κ → ℂ) :
    nrm ((∑ j, (X j + R j)) *ᵥ v) ^ 2 ≤
      4 * m * (∑ j, nrm (Qo j *ᵥ v) ^ 2 + nrm v ^ 2) := by
  set S := ∑ j, nrm (Qo j *ᵥ v) ^ 2 with hS
  set T := ∑ j, nrm (Qo j *ᵥ v) with hT
  set V := nrm v ^ 2 with hV
  have hTS : T ^ 2 ≤ m * S := sum_cs m _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hV0 : 0 ≤ V := sq_nonneg _
  -- the `R` part
  have hRv : nrm ((∑ j, R j) *ᵥ v) ≤ T := by
    rw [Matrix.sum_mulVec]
    exact (nrm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h3 j v)
  -- the `X` part
  have hXv : nrm ((∑ j, X j) *ᵥ v) ^ 2 ≤ m * S + m * V := by
    have hdiag : ∀ j k, star (X j *ᵥ v) ⬝ᵥ (X k *ᵥ v) =
        star ((X k)ᴴ *ᵥ v) ⬝ᵥ ((X j)ᴴ *ᵥ v) +
          if j = k then star (X j *ᵥ v) ⬝ᵥ (X j *ᵥ v) - star ((X j)ᴴ *ᵥ v) ⬝ᵥ ((X j)ᴴ *ᵥ v)
          else 0 := by
      intro j k
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl]; ring
      · rw [if_neg hjk, add_zero, dot_mulVec_conj, Matrix.mulVec_mulVec, h4 j k hjk,
          ← Matrix.mulVec_mulVec, dot_mulVec_conj, conjTranspose_conjTranspose]
    have hsum : star ((∑ j, X j) *ᵥ v) ⬝ᵥ ((∑ j, X j) *ᵥ v) =
        star ((∑ j, (X j)ᴴ) *ᵥ v) ⬝ᵥ ((∑ j, (X j)ᴴ) *ᵥ v) +
          ∑ j, (star (X j *ᵥ v) ⬝ᵥ (X j *ᵥ v) - star ((X j)ᴴ *ᵥ v) ⬝ᵥ ((X j)ᴴ *ᵥ v)) := by
      have e1 : star ((∑ j, X j) *ᵥ v) ⬝ᵥ ((∑ j, X j) *ᵥ v) =
          ∑ x, ∑ i, star (X i *ᵥ v) ⬝ᵥ (X x *ᵥ v) := by
        simp only [Matrix.sum_mulVec, star_sum, sum_dotProduct, dotProduct_sum]
      have e2 : star ((∑ j, (X j)ᴴ) *ᵥ v) ⬝ᵥ ((∑ j, (X j)ᴴ) *ᵥ v) =
          ∑ x, ∑ i, star ((X i)ᴴ *ᵥ v) ⬝ᵥ ((X x)ᴴ *ᵥ v) := by
        simp only [Matrix.sum_mulVec, star_sum, sum_dotProduct, dotProduct_sum]
      have e3 : ∀ x, ∑ i, star (X i *ᵥ v) ⬝ᵥ (X x *ᵥ v) =
          ∑ i, star ((X x)ᴴ *ᵥ v) ⬝ᵥ ((X i)ᴴ *ᵥ v) +
            (star (X x *ᵥ v) ⬝ᵥ (X x *ᵥ v) - star ((X x)ᴴ *ᵥ v) ⬝ᵥ ((X x)ᴴ *ᵥ v)) := by
        intro x
        rw [Finset.sum_congr rfl fun i _ => hdiag i x, Finset.sum_add_distrib,
          Finset.sum_ite_eq', if_pos (Finset.mem_univ x)]
      have e4 : ∑ x, ∑ i, star ((X x)ᴴ *ᵥ v) ⬝ᵥ ((X i)ᴴ *ᵥ v) =
          ∑ x, ∑ i, star ((X i)ᴴ *ᵥ v) ⬝ᵥ ((X x)ᴴ *ᵥ v) :=
        Finset.sum_comm
      rw [e1, e2, Finset.sum_congr rfl fun x _ => e3 x, Finset.sum_add_distrib, e4]
    rw [dot_self_eq, dot_self_eq] at hsum
    simp only [dot_self_eq] at hsum
    have hre := congrArg Complex.re hsum
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum, Complex.sub_re] at hre
    have hY : nrm ((∑ j, (X j)ᴴ) *ᵥ v) ≤ T := by
      rw [Matrix.sum_mulVec]
      exact (nrm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h2 j v)
    have hY2 : nrm ((∑ j, (X j)ᴴ) *ᵥ v) ^ 2 ≤ T ^ 2 :=
      pow_le_pow_left₀ (nrm_nonneg _) hY 2
    have hD : ∑ j, (nrm (X j *ᵥ v) ^ 2 - nrm ((X j)ᴴ *ᵥ v) ^ 2) ≤ m * V := by
      calc ∑ j, (nrm (X j *ᵥ v) ^ 2 - nrm ((X j)ᴴ *ᵥ v) ^ 2) ≤ ∑ _j : Fin m, V := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := pow_le_pow_left₀ (nrm_nonneg _) (h1 j v) 2
            have := sq_nonneg (nrm ((X j)ᴴ *ᵥ v))
            linarith
        _ = m * V := by simp
    linarith
  -- combine
  have hsplit : (∑ j, (X j + R j)) *ᵥ v = (∑ j, X j) *ᵥ v + (∑ j, R j) *ᵥ v := by
    rw [Finset.sum_add_distrib, Matrix.add_mulVec]
  rw [hsplit]
  have htri := nrm_add_le ((∑ j, X j) *ᵥ v) ((∑ j, R j) *ᵥ v)
  have hx0 := nrm_nonneg ((∑ j, X j) *ᵥ v)
  have hy0 := nrm_nonneg ((∑ j, R j) *ᵥ v)
  have hz0 := nrm_nonneg ((∑ j, X j) *ᵥ v + (∑ j, R j) *ᵥ v)
  have hR2 : nrm ((∑ j, R j) *ᵥ v) ^ 2 ≤ m * S := by
    have := pow_le_pow_left₀ hy0 hRv 2
    linarith
  have hsq : nrm ((∑ j, X j) *ᵥ v + (∑ j, R j) *ᵥ v) ^ 2 ≤
      (nrm ((∑ j, X j) *ᵥ v) + nrm ((∑ j, R j) *ᵥ v)) ^ 2 :=
    pow_le_pow_left₀ hz0 htri 2
  nlinarith [sq_nonneg (nrm ((∑ j, X j) *ᵥ v) - nrm ((∑ j, R j) *ᵥ v))]

end Abstract


/-! ### The concrete operators -/

section Concrete

variable {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (A : Matrix (Fin d) (Fin d) ℂ)

lemma P_contr (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - (projM ψ)ᴴ * projM ψ).PosSemidef := by
  rw [projM_conjTranspose, projM_mul_self ψ hψ]
  exact compl_psd ψ hψ

lemma Q_herm : (1 - projM ψ)ᴴ = 1 - projM ψ := by
  rw [conjTranspose_sub, conjTranspose_one, projM_conjTranspose]

lemma Q_idem (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - projM ψ) * (1 - projM ψ) = 1 - projM ψ := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, projM_mul_self ψ hψ]
  abel

lemma Q_contr (hψ : star ψ ⬝ᵥ ψ = 1) : (1 - (1 - projM ψ)ᴴ * (1 - projM ψ)).PosSemidef := by
  rw [Q_herm, Q_idem ψ hψ, sub_sub_cancel]
  exact projM_psd ψ

variable {n : ℕ}

lemma triple_contr (j : Fin n) {X Y Z : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ}
    (hX : (1 - Xᴴ * X).PosSemidef) (hY : (1 - Yᴴ * Y).PosSemidef)
    (v : (Fin n → Fin d × Fin r) → ℂ) :
    nrm (copyOp j (X * Y * Z) *ᵥ v) ≤ nrm (copyOp j Z *ᵥ v) := by
  rw [← copyOp_mul, ← copyOp_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (copyOp_contr j hX _).trans (copyOp_contr j hY _)

lemma Xbar_eq (hn : 1 ≤ n) :
    OnlineShadow.LogRate.Xbar ψ n A = ((1 : ℂ) / n) • ∑ j : Fin n, copyOp j (Bm A ψ) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold OnlineShadow.LogRate.Xbar OnlineShadow.LogRate.liftObs Bm
  simp only [copyOp_sub, copyOp_smul, copyOp_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, div_mul_cancel₀ (1 : ℂ) hn', one_mul]
  rfl

lemma numberOp_eq : OnlineShadow.LogRate.numberOp ψ n = ∑ j : Fin n, copyOp j (1 - projM ψ) := by
  unfold OnlineShadow.LogRate.numberOp OnlineShadow.LogRate.slotProj
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [copyOp_sub, copyOp_one]
  rfl

end Concrete

end L35Aux

namespace L49Aux

open OptimalSpectrum.Entangled ChiAux L35Aux

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

lemma kron_unitary {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    kronFamily (fun _ : Fin n => W) ∈ unitaryGroup (Fin n → ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kron_conjTranspose, kron_mul]
  have : (fun _ : Fin n => W * Wᴴ) = fun _ => (1 : Matrix ι ι ℂ) := by
    funext i; exact unitary_mul_conj hW
  rw [this, kron_one]

lemma copyOp_diagonal (j : Fin n) (g : ι → ℂ) :
    copyOp j (diagonal g) = diagonal (fun x : Fin n → ι => g (x j)) := by
  ext x y
  rw [copyOp_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    rw [Finset.prod_eq_one (fun i _ => by rw [Matrix.one_apply_eq]), mul_one]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    by_cases hj : x j = y j
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
        by_contra hcon; push Not at hcon; exact hxy (funext hcon)
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩) (by rw [Matrix.one_apply_ne hi]))
    · rw [Matrix.diagonal_apply_ne _ hj, zero_mul]

lemma copyOp_cd {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) (j : Fin n) (g : ι → ℂ) :
    copyOp j (cd W g) = cd (kronFamily (fun _ : Fin n => W)) (fun x => g (x j)) := by
  unfold cd
  rw [← copyOp_diagonal, kron_conjTranspose]
  unfold copyOp
  rw [kron_mul, kron_mul]
  congr 1
  funext i
  split_ifs
  · rfl
  · rw [Matrix.mul_one, unitary_mul_conj hW]

lemma copyOp_conj {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) (j : Fin n) (M : Matrix ι ι ℂ) :
    (kronFamily (fun _ : Fin n => W))ᴴ * copyOp j M * kronFamily (fun _ : Fin n => W) =
      copyOp j (Wᴴ * M * W) := by
  unfold copyOp
  rw [kron_conjTranspose, kron_mul, kron_mul]
  congr 1
  funext i
  split_ifs
  · rfl
  · rw [Matrix.mul_one, conj_mul_unitary hW]

lemma cd_sum {κ : Type} [Fintype κ] [DecidableEq κ] {J : Type} (s : Finset J)
    (U : Matrix κ κ ℂ) (g : J → κ → ℂ) :
    ∑ i ∈ s, cd U (g i) = cd U (fun k => ∑ i ∈ s, g i k) := by
  unfold cd
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext x y
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  split_ifs <;> simp


lemma liftObs_cd {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) (a : ι → ℝ) (M : Matrix ι ι ℂ)
    (hM : M = cd W (fun k => (a k : ℂ))) :
    OnlineShadow.LogRate.liftObs n M = cd (kronFamily (fun _ : Fin n => W))
      (fun x => (((1 / n : ℝ) * ∑ i, a (x i) : ℝ) : ℂ)) := by
  unfold OnlineShadow.LogRate.liftObs
  rw [hM]
  simp_rw [copyOp_cd hW]
  rw [cd_sum, cd_smul]
  congr 1
  funext x
  push_cast
  ring

lemma blockDiagonal_psd {m o : Type} [Fintype m] [Fintype o] [DecidableEq m] [DecidableEq o]
    (B : o → Matrix m m ℂ) (hB : ∀ c, (B c).PosSemidef) : (blockDiagonal B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact isHermitian_blockDiagonal_iff.mpr fun c => (hB c).1
  · intro v
    have : star v ⬝ᵥ (blockDiagonal B *ᵥ v) =
        ∑ c, star (fun k => v (k, c)) ⬝ᵥ (B c *ᵥ fun k => v (k, c)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, blockDiagonal_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [Finset.sum_comm]
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_eq_single c (fun b _ hb => Finset.sum_eq_zero fun i _ => if_neg (Ne.symm hb))
        (fun h => absurd (Finset.mem_univ c) h)]
      simp
    rw [this]
    exact Finset.sum_nonneg fun c _ => (hB c).dotProduct_mulVec_nonneg _

section Split

variable (j : Fin n)

lemma diag_split (g : (Fin n → ι) → ℂ) :
    diagonal g = (blockDiagonal (fun c => diagonal (fun k =>
      g ((Equiv.piSplitAt j (fun _ : Fin n => ι)).symm (k, c))))).submatrix
        (Equiv.piSplitAt j (fun _ : Fin n => ι)) (Equiv.piSplitAt j (fun _ : Fin n => ι)) := by
  set E := Equiv.piSplitAt j (fun _ : Fin n => ι) with hE
  ext x y
  rw [Matrix.submatrix_apply]
  have hx : E x = ((E x).1, (E x).2) := rfl
  have hy : E y = ((E y).1, (E y).2) := rfl
  rw [hx, hy, blockDiagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, diagonal_apply_eq, diagonal_apply_eq, ← hx, Equiv.symm_apply_apply]
  · rw [diagonal_apply_ne _ hxy]
    split_ifs with hc
    · have hk : (E x).1 ≠ (E y).1 := by
        intro hk
        exact hxy (E.injective (Prod.ext hk hc))
      rw [diagonal_apply_ne _ hk]
    · rfl

lemma copyOp_split (Q' : Matrix ι ι ℂ) :
    copyOp j Q' = (blockDiagonal (fun _ : ({i // i ≠ j} → ι) => Q')).submatrix
        (Equiv.piSplitAt j (fun _ : Fin n => ι)) (Equiv.piSplitAt j (fun _ : Fin n => ι)) := by
  rw [copyOp_eq_submatrix]
  congr 1
  ext ⟨k, c⟩ ⟨k', c'⟩
  rw [Matrix.kronecker_apply, blockDiagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma sandwich_split (g h : (Fin n → ι) → ℂ) (Q' : Matrix ι ι ℂ) :
    diagonal g * copyOp j Q' * diagonal h =
      (blockDiagonal (fun c => diagonal (fun k =>
        g ((Equiv.piSplitAt j (fun _ : Fin n => ι)).symm (k, c))) * Q' * diagonal (fun k =>
        h ((Equiv.piSplitAt j (fun _ : Fin n => ι)).symm (k, c))))).submatrix
        (Equiv.piSplitAt j (fun _ : Fin n => ι)) (Equiv.piSplitAt j (fun _ : Fin n => ι)) := by
  rw [diag_split j g, diag_split j h, copyOp_split j Q', submatrix_mul_equiv,
    submatrix_mul_equiv, ← blockDiagonal_mul, ← blockDiagonal_mul]

end Split


/-! ### The analytic core -/

section Core

variable (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x ∧ f x ≤ 1)
  (hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1))

include hf in
lemma alpha_eq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ((Real.sqrt (1 - f x) : ℝ) : ℂ) + Complex.I * ((Real.sqrt (f x) : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((Real.arcsin (Real.sqrt (f x)) : ℝ) : ℂ)) := by
  have h0 := (hf x hx).1
  have h1 := (hf x hx).2
  have hs0 : 0 ≤ Real.sqrt (f x) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (f x) ≤ 1 := Real.sqrt_le_one.mpr h1
  rw [show Complex.I * ((Real.arcsin (Real.sqrt (f x)) : ℝ) : ℂ) =
      ((Real.arcsin (Real.sqrt (f x)) : ℝ) : ℂ) * Complex.I from mul_comm _ _,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arcsin, Real.sin_arcsin (by linarith) hs1, Real.sq_sqrt h0.le]
  ring

include hf hmono in
lemma alpha_mono (y x : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hyx : y ≤ x) :
    Real.arcsin (Real.sqrt (f y)) ≤ Real.arcsin (Real.sqrt (f x)) :=
  Real.arcsin_le_arcsin (Real.sqrt_le_sqrt (hmono hy hx hyx))

include hf hmono in
lemma alpha_lip (hα : DifferentiableOn ℝ (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1))
    (L : ℝ)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1) x ≤
        L * Real.sqrt (f x))
    (y x : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    Real.arcsin (Real.sqrt (f x)) - Real.arcsin (Real.sqrt (f y)) ≤
      |L| * Real.sqrt (f x) * (x - y) := by
  set α := fun x => Real.arcsin (Real.sqrt (f x)) with hαdef
  have hsub : Set.Icc y x ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hy0 hx1
  have hcont : ContinuousOn α (Set.Icc y x) := (hα.continuousOn).mono hsub
  have hint : interior (Set.Icc y x) = Set.Ioo y x := interior_Icc
  have hnhds : ∀ z ∈ Set.Ioo y x, Set.Icc (0 : ℝ) 1 ∈ nhds z := fun z hz =>
    Icc_mem_nhds (by linarith [hz.1]) (by linarith [hz.2])
  have hdiff : DifferentiableOn ℝ α (interior (Set.Icc y x)) := by
    rw [hint]
    intro z hz
    exact ((hα z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableAt (hnhds z hz)).differentiableWithinAt
  have hder : ∀ z ∈ interior (Set.Icc y x), deriv α z ≤ |L| * Real.sqrt (f x) := by
    rw [hint]
    intro z hz
    have hzI : z ∈ Set.Icc (0 : ℝ) 1 := hsub (Set.Ioo_subset_Icc_self hz)
    rw [← derivWithin_of_mem_nhds (hnhds z hz)]
    calc derivWithin α (Set.Icc 0 1) z ≤ L * Real.sqrt (f z) := hL z hzI
      _ ≤ |L| * Real.sqrt (f z) := mul_le_mul_of_nonneg_right (le_abs_self L) (Real.sqrt_nonneg _)
      _ ≤ |L| * Real.sqrt (f x) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg L)
          exact Real.sqrt_le_sqrt (hmono hzI (hsub (Set.right_mem_Icc.mpr hyx)) hz.2.le)
  exact (convex_Icc y x).image_sub_le_mul_sub_of_deriv_le hcont hdiff hder y
    (Set.left_mem_Icc.mpr hyx) x (Set.right_mem_Icc.mpr hyx) hyx

include hf hmono in
lemma core_bound (hα : DifferentiableOn ℝ (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1))
    (L : ℝ)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1) x ≤
        L * Real.sqrt (f x))
    (m : ℕ) (hm : 1 ≤ m) (y x : ℝ) (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx1 : x ≤ 1)
    (hxy : x - y ≤ 1 / (m : ℝ)) :
    ‖Complex.exp (-(Complex.I * ((Real.arcsin (Real.sqrt (f y)) : ℝ) : ℂ))) *
        (((Real.sqrt (1 - f x) : ℝ) : ℂ) + Complex.I * ((Real.sqrt (f x) : ℝ) : ℂ)) - 1‖ ^ 2 ≤
      L ^ 2 / (m : ℝ) ^ 2 * f x := by
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0, hyx.trans hx1⟩
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0.trans hyx, hx1⟩
  rw [alpha_eq f hf x hxI, ← Complex.exp_add]
  set θ := Real.arcsin (Real.sqrt (f x)) - Real.arcsin (Real.sqrt (f y)) with hθ
  have he : -(Complex.I * ((Real.arcsin (Real.sqrt (f y)) : ℝ) : ℂ)) +
      Complex.I * ((Real.arcsin (Real.sqrt (f x)) : ℝ) : ℂ) = Complex.I * ((θ : ℝ) : ℂ) := by
    rw [hθ]; push_cast; ring
  rw [he]
  have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (alpha_mono f hf hmono y x hyI hxI hyx)
  have hθ1 := alpha_lip f hf hmono hα L hL y x hy0 hyx hx1
  rw [← hθ] at hθ1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hfx := (hf x hxI).1
  have hs : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hfx.le
  have hθ2 : θ ≤ |L| * Real.sqrt (f x) * (1 / m) := by
    calc θ ≤ |L| * Real.sqrt (f x) * (x - y) := hθ1
      _ ≤ |L| * Real.sqrt (f x) * (1 / m) :=
          mul_le_mul_of_nonneg_left hxy (mul_nonneg (abs_nonneg L) (Real.sqrt_nonneg _))
  have hn2 : ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [Real.norm_eq_abs, sq_abs] at this
  calc ‖Complex.exp (Complex.I * ((θ : ℝ) : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := hn2
    _ ≤ (|L| * Real.sqrt (f x) * (1 / m)) ^ 2 := pow_le_pow_left₀ hθ0 hθ2 2
    _ = L ^ 2 / (m : ℝ) ^ 2 * f x := by
        rw [mul_pow, mul_pow, sq_abs, hs]
        field_simp

end Core


/-! ### One block -/

lemma block_psd {κ : Type} [Fintype κ] [DecidableEq κ] (W : Matrix κ κ ℂ)
    (hW : W ∈ unitaryGroup κ ℂ) (Q : Matrix κ κ ℂ) (hQ0 : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x ∧ f x ≤ 1)
    (hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1))
    (hα : DifferentiableOn ℝ (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1))
    (L R : ℝ)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1) x ≤
        L * Real.sqrt (f x))
    (m : ℕ) (hm : 1 ≤ m)
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y - x → y - x ≤ 1 / (m : ℝ) →
      f y ≤ R * f x)
    (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y + 1 / (m : ℝ) ≤ 1) (μ : κ → ℝ)
    (hμ : ∀ k, y ≤ μ k ∧ μ k ≤ y + 1 / (m : ℝ)) :
    ((((R * (1 + Real.sqrt R) * L ^ 2 / (m : ℝ) ^ 2 : ℝ)) : ℂ) •
        cd W (fun k => ((f (μ k) : ℝ) : ℂ)) -
      (OnlineShadow.LogRate.measChannel (cd W (fun k => ((f (μ k) : ℝ) : ℂ))) Q - Q)).PosSemidef := by
  set Fc := cd W (fun k => ((f (μ k) : ℝ) : ℂ)) with hFc
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hyI : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy0, by
    have : (0 : ℝ) ≤ 1 / m := by positivity
    linarith⟩
  have hy'I : y + 1 / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hy1⟩
  have hμI : ∀ k, μ k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨hy0.trans (hμ k).1, (hμ k).2.trans hy1⟩
  have hf0 : ∀ k, 0 ≤ f (μ k) := fun k => (hf _ (hμI k)).1.le
  have hf1 : ∀ k, f (μ k) ≤ 1 := fun k => (hf _ (hμI k)).2
  -- `Fc` is an effect
  have h1F : 1 - Fc = cd W (fun k => ((1 - f (μ k) : ℝ) : ℂ)) := by
    rw [hFc, ← cd_one W hW, cd_sub]
    congr 1; funext k; push_cast; ring
  have hFpsd : Fc.PosSemidef := by
    rw [hFc, ← Matrix.nonneg_iff_posSemidef]; exact cd_nonneg W _ hf0
  have hFeff : ShadowTomography.UpperBound.IsEffect Fc := by
    refine ⟨hFpsd, ?_⟩
    rw [h1F, ← Matrix.nonneg_iff_posSemidef]
    exact cd_nonneg W _ fun k => sub_nonneg.mpr (hf1 k)
  obtain ⟨hUu, hmeas⟩ := OnlineShadow.LogRate.eq_8 Fc hFeff
  set U := cfc Real.sqrt (1 - Fc) + Complex.I • cfc Real.sqrt Fc with hUdef
  set u : κ → ℂ := fun k => ((Real.sqrt (1 - f (μ k)) : ℝ) : ℂ) +
    Complex.I * ((Real.sqrt (f (μ k)) : ℝ) : ℂ) with hu
  have hUcd : U = cd W u := by
    rw [hUdef, h1F, hFc, cfc_cd hW, cfc_cd hW, cd_smul, cd_add]
  set α := fun x => Real.arcsin (Real.sqrt (f x)) with hαdef
  set ζ := Complex.exp (-(Complex.I * ((α y : ℝ) : ℂ))) with hζ
  have hζn : star ζ * ζ = 1 := by
    rw [hζ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    rw [show (starRingEnd ℂ) (-(Complex.I * ((α y : ℝ) : ℂ))) + -(Complex.I * ((α y : ℝ) : ℂ)) = 0 by
      rw [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring]
    exact Complex.exp_zero
  have hζn' : ζ * star ζ = 1 := by rw [mul_comm]; exact hζn
  set V := ζ • U with hV
  have hVu : V ∈ unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hV, star_smul, smul_mul_smul_comm, hζn',
      one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp hUu
  have hVcd : V = cd W (fun k => ζ * u k) := by
    rw [hV, hUcd, cd_smul]
  have hVF : V * Fc = Fc * V := by
    rw [hVcd, hFc, cd_mul hW, cd_mul hW]
    congr 1; funext k; ring
  -- the damage bound
  have hVa : ((((L ^ 2 / (m : ℝ) ^ 2 : ℝ)) : ℂ) • Fc - (V - 1)ᴴ * (V - 1)).PosSemidef := by
    rw [hVcd, ← cd_one W hW, cd_sub, cd_conjTranspose, cd_mul hW, hFc, cd_smul, cd_sub,
      ← Matrix.nonneg_iff_posSemidef]
    have := cd_nonneg W (fun k => L ^ 2 / (m : ℝ) ^ 2 * f (μ k) - ‖ζ * u k - 1‖ ^ 2) (fun k => by
      have hc := core_bound f hf hmono hα L hL m hm y (μ k) hy0 (hμ k).1 (hμI k).2
        (by linarith [(hμ k).2])
      rw [sub_nonneg]
      exact hc)
    convert this using 2
    funext k
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  -- lower and upper bounds on `Fc`
  have hFlo : (Fc - ((f y : ℝ) : ℂ) • (1 : Matrix κ κ ℂ)).PosSemidef := by
    rw [hFc, ← cd_one W hW, cd_smul, cd_sub, ← Matrix.nonneg_iff_posSemidef]
    have := cd_nonneg W (fun k => f (μ k) - f y) (fun k =>
      sub_nonneg.mpr (hmono hyI (hμI k) (hμ k).1))
    convert this using 2; funext k; push_cast; ring
  have hFhi : (((f (y + 1 / (m : ℝ)) : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) - Fc).PosSemidef := by
    rw [hFc, ← cd_one W hW, cd_smul, cd_sub, ← Matrix.nonneg_iff_posSemidef]
    have := cd_nonneg W (fun k => f (y + 1 / (m : ℝ)) - f (μ k)) (fun k =>
      sub_nonneg.mpr (hmono (hμI k) hy'I (hμ k).2))
    convert this using 2; funext k; push_cast; ring
  have hfy := (hf y hyI).1
  have hfy' := hf (y + 1 / (m : ℝ)) hy'I
  have h48 := OnlineShadow.LogRate.lemma_4_8 Fc V Q (f y) (f (y + 1 / (m : ℝ)))
    (L ^ 2 / (m : ℝ) ^ 2) hfy (hmono hyI hy'I (by linarith [show (0:ℝ) ≤ 1 / m by positivity]))
    hfy'.2 hFlo hFhi hVu hVF (by positivity) hVa hQ0 hQ1
  -- `V` and `U` give the same channel
  have hVU : (1 / 2 : ℂ) • (Vᴴ * Q * V + V * Q * Vᴴ) =
      OnlineShadow.LogRate.measChannel Fc Q := by
    rw [hmeas Q, hV, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hζn, hζn', one_smul, one_smul]
  rw [hVU] at h48
  -- compare the constants
  have hR1 : 1 ≤ R := by
    have := hR y hyI y hyI (by rw [sub_self]) (by rw [sub_self]; positivity)
    by_contra h
    push Not at h
    nlinarith
  have hratio : f (y + 1 / (m : ℝ)) / f y ≤ R := by
    rw [div_le_iff₀ hfy]
    exact hR y hyI (y + 1 / (m : ℝ)) hy'I (by rw [add_sub_cancel_left]; positivity)
      (by rw [add_sub_cancel_left])
  have hsq : Real.sqrt (f (y + 1 / (m : ℝ)) / f y) ≤ Real.sqrt R := Real.sqrt_le_sqrt hratio
  have hcoef : 0 ≤ R * (1 + Real.sqrt R) * L ^ 2 / (m : ℝ) ^ 2 -
      L ^ 2 / (m : ℝ) ^ 2 * (1 + Real.sqrt (f (y + 1 / (m : ℝ)) / f y)) := by
    have hL2 : 0 ≤ L ^ 2 / (m : ℝ) ^ 2 := by positivity
    have hsR : 0 ≤ Real.sqrt R := Real.sqrt_nonneg R
    have : (1 + Real.sqrt (f (y + 1 / (m : ℝ)) / f y)) ≤ R * (1 + Real.sqrt R) := by
      nlinarith
    have := mul_le_mul_of_nonneg_left this hL2
    have e : R * (1 + Real.sqrt R) * L ^ 2 / (m : ℝ) ^ 2 =
        L ^ 2 / (m : ℝ) ^ 2 * (R * (1 + Real.sqrt R)) := by ring
    rw [e]
    linarith
  have hsplit : (((R * (1 + Real.sqrt R) * L ^ 2 / (m : ℝ) ^ 2 : ℝ)) : ℂ) • Fc -
      (OnlineShadow.LogRate.measChannel Fc Q - Q) =
      (((R * (1 + Real.sqrt R) * L ^ 2 / (m : ℝ) ^ 2 -
        L ^ 2 / (m : ℝ) ^ 2 * (1 + Real.sqrt (f (y + 1 / (m : ℝ)) / f y)) : ℝ)) : ℂ) • Fc +
      ((((L ^ 2 / (m : ℝ) ^ 2 * (1 + Real.sqrt (f (y + 1 / (m : ℝ)) / f y)) : ℝ)) : ℂ) • Fc -
        (OnlineShadow.LogRate.measChannel Fc Q - Q)) := by
    rw [Complex.ofReal_sub, sub_smul]
    abel
  rw [hsplit]
  exact (hFpsd.smul (by exact_mod_cast hcoef)).add h48


lemma conj_cd {κ : Type} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ ℂ}
    (hU : U ∈ unitaryGroup κ ℂ) (g : κ → ℂ) : Uᴴ * cd U g * U = diagonal g := by
  unfold cd
  rw [show Uᴴ * (U * diagonal g * Uᴴ) * U = (Uᴴ * U) * diagonal g * (Uᴴ * U) by
    simp only [Matrix.mul_assoc], conj_mul_unitary hU, Matrix.one_mul, Matrix.mul_one]

lemma conj_sandwich {κ : Type} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ ℂ}
    (hU : U ∈ unitaryGroup κ ℂ) (g h : κ → ℂ) (X : Matrix κ κ ℂ) :
    Uᴴ * (cd U g * X * cd U h) * U = diagonal g * (Uᴴ * X * U) * diagonal h := by
  rw [← conj_cd hU g, ← conj_cd hU h]
  rw [show Uᴴ * cd U g * U * (Uᴴ * X * U) * (Uᴴ * cd U h * U) =
      Uᴴ * cd U g * (U * Uᴴ) * X * (U * Uᴴ) * cd U h * U by simp only [Matrix.mul_assoc],
    unitary_mul_conj hU, Matrix.mul_one, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

lemma cfc_one_sub_cd {κ : Type} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ ℂ}
    (hU : U ∈ unitaryGroup κ ℂ) (p : κ → ℝ) (g : ℝ → ℝ) :
    cfc g (1 - cd U (fun k => ((p k : ℝ) : ℂ))) = cd U (fun k => ((g (1 - p k) : ℝ) : ℂ)) := by
  have : 1 - cd U (fun k => ((p k : ℝ) : ℂ)) = cd U (fun k => ((1 - p k : ℝ) : ℂ)) := by
    rw [← cd_one U hU, cd_sub]
    congr 1; funext k; push_cast; ring
  rw [this, cfc_cd hU]

lemma sum_split_ne (j : Fin n) (a : ι → ℝ) (k : ι) (c : {i // i ≠ j} → ι) :
    ∑ i, a (((Equiv.piSplitAt j (fun _ : Fin n => ι)).symm (k, c)) i) =
      a k + ∑ i : {i // i ≠ j}, a (c i) := by
  set E := Equiv.piSplitAt j (fun _ : Fin n => ι) with hE
  have h := E.apply_symm_apply (k, c)
  have h1 : (E.symm (k, c)) j = k := congrArg Prod.fst h
  have h2 : (fun i : {i // i ≠ j} => (E.symm (k, c)) i) = c := congrArg Prod.snd h
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, h1]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [← congrFun h2 i]

lemma card_ne (j : Fin n) : (Fintype.card {i // i ≠ j} : ℝ) = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 j)
  push_cast [this]
  ring


lemma block_combo {α o κ : Type} [Fintype κ] [DecidableEq κ] [Fintype o] [DecidableEq o]
    (E : α ≃ κ × o) (c : ℂ) (D1 D2 D3 D4 : o → Matrix κ κ ℂ) :
    c • (blockDiagonal D1).submatrix E E - ((blockDiagonal D2).submatrix E E +
      (blockDiagonal D3).submatrix E E - (blockDiagonal D4).submatrix E E) =
    (blockDiagonal (fun t => c • D1 t - (D2 t + D3 t - D4 t))).submatrix E E := by
  ext x y
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    blockDiagonal_apply]
  split_ifs <;> simp

end L49Aux

open OnlineShadow.LogRate OptimalSpectrum.Entangled ChiAux L35Aux L49Aux in
theorem L49Aux.lemma49 {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (n : ℕ) (hn : 1 ≤ n)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (f : ℝ → ℝ) (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x ∧ f x ≤ 1)
    (hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1))
    (hα : DifferentiableOn ℝ (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1))
    (L R : ℝ)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1) x ≤
        L * Real.sqrt (f x))
    (hR : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y - x → y - x ≤ 1 / (n : ℝ) →
      f y ≤ R * f x) :
    let F := cfc f (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))
    ((((R * (1 + Real.sqrt R) * L ^ 2 / n : ℝ)) : ℂ) • F -
      (measChannel F (numberOp ψ n) - numberOp ψ n)).PosSemidef := by
  intro F
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := by
    have : star ψ ⬝ᵥ ψ = ((∑ x, ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [this, hψ, Complex.ofReal_one]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- spectral data of `A ⊗ 1`
  have hH := Aop_herm (r := r) A hA
  obtain ⟨W, hW, a, ha⟩ : ∃ W : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ,
      W ∈ unitaryGroup (Fin d × Fin r) ℂ ∧ ∃ a : Fin d × Fin r → ℝ,
      Aop (r := r) A = cd W (fun k => (a k : ℂ)) := by
    refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have ha0 : ∀ k, 0 ≤ a k := by
    intro k
    have h1 := (Aop_psd (r := r) hA).dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, cd_quad_col hW] at h1
    exact_mod_cast h1
  have ha1 : ∀ k, a k ≤ 1 := by
    intro k
    have h1 := (Aop_compl_psd (r := r) hA).dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, ← cd_one W hW, cd_sub, cd_quad_col hW] at h1
    have := (Complex.nonneg_iff.mp h1).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
    linarith
  set Wt := kronFamily (fun _ : Fin n => W) with hWtdef
  have hWt : Wt ∈ unitaryGroup _ ℂ := kron_unitary hW
  set lam : (Fin n → Fin d × Fin r) → ℝ := fun x => (1 / n : ℝ) * ∑ i, a (x i) with hlam
  have hlift : liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) =
      cd Wt (fun x => ((lam x : ℝ) : ℂ)) := liftObs_cd hW a (Aop A) ha
  have hF : F = cd Wt (fun x => ((f (lam x) : ℝ) : ℂ)) := by
    simp only [F]; rw [hlift, cfc_cd hWt]
  have hsF : cfc Real.sqrt F = cd Wt (fun x => ((Real.sqrt (f (lam x)) : ℝ) : ℂ)) := by
    rw [hF, cfc_cd hWt]
  have hs1F : cfc Real.sqrt (1 - F) = cd Wt (fun x => ((Real.sqrt (1 - f (lam x)) : ℝ) : ℂ)) := by
    rw [hF, cfc_one_sub_cd hWt]
  set Q : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ := 1 - projM ψ with hQ
  have hQ0 : Q.PosSemidef := compl_psd ψ hψ1
  have hQ1 : (1 - Q).PosSemidef := by rw [hQ, sub_sub_cancel]; exact projM_psd ψ
  set Q' := Wᴴ * Q * W with hQ'
  have hQ'0 : Q'.PosSemidef := by
    have := hQ0.conjTranspose_mul_mul_same W
    simpa using this
  have hQ'1 : (1 - Q').PosSemidef := by
    have := hQ1.conjTranspose_mul_mul_same W
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, conj_mul_unitary hW] at this
    exact this
  set κ := R * (1 + Real.sqrt R) * L ^ 2 / n with hκ
  -- each slot
  have key : ∀ j : Fin n, ((((κ / n : ℝ)) : ℂ) • F -
      (measChannel F (copyOp j Q) - copyOp j Q)).PosSemidef := by
    intro j
    set E := Equiv.piSplitAt j (fun _ : Fin n => Fin d × Fin r) with hE
    set sc : ({i // i ≠ j} → Fin d × Fin r) → ℝ := fun c => ∑ i : {i // i ≠ j}, a (c i) with hsc
    have hlamc : ∀ k c, lam (E.symm (k, c)) = sc c / n + a k / n := by
      intro k c
      simp only [hlam, hsc]
      rw [sum_split_ne j a k c]
      ring
    have hsc0 : ∀ c, 0 ≤ sc c := fun c => Finset.sum_nonneg fun i _ => ha0 _
    have hsc1 : ∀ c, sc c ≤ n - 1 := by
      intro c
      calc sc c ≤ ∑ _i : {i // i ≠ j}, (1 : ℝ) := Finset.sum_le_sum fun i _ => ha1 _
        _ = n - 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_ne j]
    -- the block matrices
    set B : ({i // i ≠ j} → Fin d × Fin r) → Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
      fun c => (((κ / n : ℝ)) : ℂ) • diagonal (fun k => ((f (lam (E.symm (k, c))) : ℝ) : ℂ)) -
        (diagonal (fun k => ((Real.sqrt (f (lam (E.symm (k, c)))) : ℝ) : ℂ)) * Q' *
            diagonal (fun k => ((Real.sqrt (f (lam (E.symm (k, c)))) : ℝ) : ℂ)) +
          diagonal (fun k => ((Real.sqrt (1 - f (lam (E.symm (k, c)))) : ℝ) : ℂ)) * Q' *
            diagonal (fun k => ((Real.sqrt (1 - f (lam (E.symm (k, c)))) : ℝ) : ℂ)) - Q')
      with hB
    have hBpsd : ∀ c, (B c).PosSemidef := by
      intro c
      have hblk := block_psd W hW Q hQ0 hQ1 f hf hmono hα L R hL n hn hR (sc c / n)
        (div_nonneg (hsc0 c) hn'.le) (by
          rw [← add_div, div_le_one hn']
          linarith [hsc1 c])
        (fun k => lam (E.symm (k, c))) (fun k => by
          rw [hlamc k c]
          constructor
          · linarith [div_nonneg (ha0 k) hn'.le]
          · have : a k / n ≤ 1 / n := div_le_div_of_nonneg_right (ha1 k) hn'.le
            linarith)
      have hconj := hblk.conjTranspose_mul_mul_same W
      convert hconj using 1
      simp only [hB, measChannel]
      rw [cfc_cd hW, cfc_one_sub_cd hW]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [conj_cd hW, conj_sandwich hW, conj_sandwich hW]
      congr 2
      rw [show (κ / n : ℝ) = R * (1 + Real.sqrt R) * L ^ 2 / (n : ℝ) ^ 2 by rw [hκ]; ring]
    -- the conjugated slot term is block diagonal
    have hM : Wtᴴ * ((((κ / n : ℝ)) : ℂ) • F - (measChannel F (copyOp j Q) - copyOp j Q)) * Wt =
        (blockDiagonal B).submatrix E E := by
      simp only [measChannel]
      rw [hsF, hs1F, hF]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
      rw [conj_cd hWt, conj_sandwich hWt, conj_sandwich hWt, copyOp_conj hW]
      rw [sandwich_split j, sandwich_split j, diag_split j, copyOp_split j]
      rw [block_combo]
    have hMpsd : (Wtᴴ * ((((κ / n : ℝ)) : ℂ) • F - (measChannel F (copyOp j Q) - copyOp j Q)) *
        Wt).PosSemidef := by
      rw [hM]
      exact (posSemidef_submatrix_equiv E).mpr (blockDiagonal_psd B hBpsd)
    have hback := hMpsd.mul_mul_conjTranspose_same Wt
    rw [show Wt * (Wtᴴ * ((((κ / n : ℝ)) : ℂ) • F - (measChannel F (copyOp j Q) - copyOp j Q)) *
        Wt) * Wtᴴ = (Wt * Wtᴴ) * ((((κ / n : ℝ)) : ℂ) • F -
          (measChannel F (copyOp j Q) - copyOp j Q)) * (Wt * Wtᴴ) by
        simp only [Matrix.mul_assoc], unitary_mul_conj hWt, Matrix.one_mul, Matrix.mul_one] at hback
    exact hback
  -- sum over the slots
  have hN := numberOp_eq (n := n) ψ
  have hmeasN : measChannel F (numberOp ψ n) = ∑ j : Fin n, measChannel F (copyOp j Q) := by
    rw [hN]
    simp only [measChannel, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rfl
  have hsum : (((κ : ℝ)) : ℂ) • F - (measChannel F (numberOp ψ n) - numberOp ψ n) =
      ∑ j : Fin n, ((((κ / n : ℝ)) : ℂ) • F - (measChannel F (copyOp j Q) - copyOp j Q)) := by
    rw [hmeasN, hN, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 2
    push_cast
    field_simp
  show (((κ : ℝ)) : ℂ) • F - (measChannel F (numberOp ψ n) - numberOp ψ n) |>.PosSemidef
  rw [hsum]
  exact Matrix.posSemidef_sum _ fun j _ => key j

namespace C46Aux

open ChiAux L35Aux OnlineShadow.LogRate

lemma trace_mul_psd {κ : Type} [Fintype κ] [DecidableEq κ] {M τ : Matrix κ κ ℂ}
    (hM : M.PosSemidef) (hτ : τ.PosSemidef) : 0 ≤ (M * τ).trace.re := by
  obtain ⟨V, hV, t, ht⟩ : ∃ V : Matrix κ κ ℂ, V ∈ unitaryGroup κ ℂ ∧ ∃ t : κ → ℝ,
      τ = cd V (fun k => (t k : ℂ)) := by
    refine ⟨hτ.1.eigenvectorUnitary, hτ.1.eigenvectorUnitary.2, hτ.1.eigenvalues, ?_⟩
    have := hτ.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have ht0 : ∀ k, 0 ≤ t k := by
    intro k
    have h1 := hτ.dotProduct_mulVec_nonneg (V *ᵥ Pi.single k 1)
    rw [ht, cd_quad_col hV] at h1
    exact_mod_cast h1
  have hK : (Vᴴ * M * V).PosSemidef := by
    have := hM.conjTranspose_mul_mul_same V
    simpa using this
  rw [ht]
  unfold cd
  have : Matrix.trace (M * (V * diagonal (fun k => (t k : ℂ)) * Vᴴ)) =
      Matrix.trace ((Vᴴ * M * V) * diagonal (fun k => (t k : ℂ))) := by
    rw [show M * (V * diagonal (fun k => (t k : ℂ)) * Vᴴ) =
        (M * V * diagonal (fun k => (t k : ℂ))) * Vᴴ by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have h0 := (Complex.nonneg_iff.mp (hK.diag_nonneg (i := k)))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg h0.1 (ht0 k)


lemma logistic_pos (b lam x : ℝ) : 0 < logistic b lam x := by
  unfold logistic; positivity

lemma logistic_lt_one (b lam x : ℝ) : logistic b lam x < 1 := by
  unfold logistic
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (lam * (b - x))]

lemma logistic_hasDeriv (b lam x : ℝ) :
    HasDerivAt (logistic b lam) (lam * logistic b lam x * (1 - logistic b lam x)) x := by
  have hg : HasDerivAt (fun x => 1 + Real.exp (lam * (b - x)))
      (Real.exp (lam * (b - x)) * (lam * (0 - 1))) x := by
    have h1 : HasDerivAt (fun x => lam * (b - x)) (lam * (0 - 1)) x :=
      ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul lam
    exact (h1.exp).const_add 1
  have hpos : (1 + Real.exp (lam * (b - x))) ≠ 0 := by positivity
  have key := (hasDerivAt_const x (1 : ℝ)).div hg hpos
  have hfun : logistic b lam = fun x => 1 / (1 + Real.exp (lam * (b - x))) := by
    funext y; rfl
  rw [hfun]
  refine key.congr_deriv ?_
  field_simp
  ring

lemma logistic_mono (b lam : ℝ) (hlam : 0 < lam) : Monotone (logistic b lam) := by
  intro x y hxy
  unfold logistic
  apply one_div_le_one_div_of_le (by positivity)
  have : Real.exp (lam * (b - y)) ≤ Real.exp (lam * (b - x)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  linarith

/-- The derivative of `α = arcsin √f` for the logistic `f`. -/
lemma alpha_hasDeriv (b lam x : ℝ) :
    HasDerivAt (fun x => Real.arcsin (Real.sqrt (logistic b lam x)))
      (lam / 2 * Real.sqrt (logistic b lam x) * Real.sqrt (1 - logistic b lam x)) x := by
  set p := logistic b lam x with hp
  have hp0 : 0 < p := logistic_pos b lam x
  have hp1 : p < 1 := logistic_lt_one b lam x
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hs1 : Real.sqrt p < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using hp1
  have hq0 : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr (by linarith)
  have h1 := logistic_hasDeriv b lam x
  have h2 := (Real.hasDerivAt_sqrt hp0.ne').comp x h1
  have h3 := (Real.hasDerivAt_arcsin (by linarith) hs1.ne).comp x h2
  have h3' : HasDerivAt (fun x => Real.arcsin (Real.sqrt (logistic b lam x)))
      (1 / Real.sqrt (1 - Real.sqrt p ^ 2) * (1 / (2 * Real.sqrt p) * (lam * p * (1 - p)))) x := h3
  refine h3'.congr_deriv ?_
  rw [Real.sq_sqrt hp0.le]
  have e1 : p = Real.sqrt p * Real.sqrt p := (Real.mul_self_sqrt hp0.le).symm
  have e2 : 1 - p = Real.sqrt (1 - p) * Real.sqrt (1 - p) := (Real.mul_self_sqrt (by linarith)).symm
  field_simp
  rw [Real.sq_sqrt (show (0 : ℝ) ≤ 1 - p by linarith), Real.sq_sqrt hp0.le]
  ring

end C46Aux

open OnlineShadow.LogRate OptimalSpectrum.Entangled ChiAux L35Aux L49Aux C46Aux in
theorem solution {d r : ℕ} (ψ : Fin d × Fin r → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) (n : ℕ)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (b lam : ℝ) (hlam : 0 < lam) (hlamn : lam ≤ n)
    (τ : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ) (hτ : τ.PosSemidef) :
    let F := cfc (logistic b lam) (liftObs n (A ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)))
    energy ψ n (measChannel F τ) - energy ψ n τ ≤ 2 * lam ^ 2 / (n : ℝ) ^ 2 * (F * τ).trace.re := by
  intro F
  have hn' : (0 : ℝ) < n := lt_of_lt_of_le hlam hlamn
  have hn : 1 ≤ n := by
    have : (0 : ℕ) < n := by exact_mod_cast hn'
    omega
  set f := logistic b lam with hfdef
  have hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < f x ∧ f x ≤ 1 := fun x _ =>
    ⟨logistic_pos b lam x, (logistic_lt_one b lam x).le⟩
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) 1) := (logistic_mono b lam hlam).monotoneOn _
  have hα : DifferentiableOn ℝ (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1) :=
    fun x _ => (alpha_hasDeriv b lam x).differentiableAt.differentiableWithinAt
  have hL : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun x => Real.arcsin (Real.sqrt (f x))) (Set.Icc (0 : ℝ) 1) x ≤
        lam / 2 * Real.sqrt (f x) := by
    intro x hx
    rw [(alpha_hasDeriv b lam x).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)]
    have hq : Real.sqrt (1 - f x) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [logistic_pos b lam x])
    have : 0 ≤ lam / 2 * Real.sqrt (f x) := by positivity
    calc lam / 2 * Real.sqrt (logistic b lam x) * Real.sqrt (1 - logistic b lam x)
        ≤ lam / 2 * Real.sqrt (logistic b lam x) * 1 := mul_le_mul_of_nonneg_left hq this
      _ = lam / 2 * Real.sqrt (f x) := by rw [mul_one]
  set R := Real.exp (lam / n) with hRdef
  have hR : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ y - x → y - x ≤ 1 / (n : ℝ) →
      f y ≤ R * f x := by
    intro x _ y _ h0 h1
    simp only [hfdef, logistic]
    have hE := Real.exp_pos (lam * (b - y))
    have hexp : Real.exp (lam * (b - x)) = Real.exp (lam * (y - x)) * Real.exp (lam * (b - y)) := by
      rw [← Real.exp_add]; ring_nf
    have hge1 : 1 ≤ Real.exp (lam * (y - x)) := Real.one_le_exp (by positivity)
    have hle : Real.exp (lam * (y - x)) ≤ R := by
      rw [hRdef]
      apply Real.exp_le_exp.mpr
      calc lam * (y - x) ≤ lam * (1 / n) := mul_le_mul_of_nonneg_left h1 hlam.le
        _ = lam / n := by ring
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, hexp]
    nlinarith [Real.exp_pos (lam * (y - x))]
  have h49 := lemma49 ψ hψ n hn A hA f hf hmono hα (lam / 2) R hL hR
  -- the constant
  have hc : R * (1 + Real.sqrt R) * (lam / 2) ^ 2 / n ≤ 2 * lam ^ 2 / n := by
    have hR1 : R ≤ Real.exp 1 := Real.exp_le_exp.mpr (by rw [div_le_one hn']; exact hlamn)
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsR : Real.sqrt R ≤ 1.7 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hR0 : 0 < R := Real.exp_pos _
    have hprod : R * (1 + Real.sqrt R) ≤ 8 := by
      have := Real.sqrt_nonneg R
      nlinarith
    rw [div_le_div_iff_of_pos_right hn']
    nlinarith [sq_nonneg lam]
  -- traces
  set N := numberOp ψ n with hN
  have hFpsd : F.PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]
    exact cfc_nonneg (fun x _ => (logistic_pos b lam x).le)
  have hcyc : ∀ S X : Matrix (Fin n → Fin d × Fin r) (Fin n → Fin d × Fin r) ℂ,
      (S * X * S * τ).trace = (X * (S * τ * S)).trace := by
    intro S X
    rw [show S * X * S * τ = S * (X * S * τ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have htr : (measChannel F N * τ).trace = (N * measChannel F τ).trace := by
    simp only [measChannel, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
    rw [hcyc, hcyc]
  have h1 := trace_mul_psd h49 hτ
  have h2 := trace_mul_psd hFpsd hτ
  rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
    htr] at h1
  unfold energy
  have hcF : R * (1 + Real.sqrt R) * (lam / 2) ^ 2 / n * (F * τ).trace.re ≤
      2 * lam ^ 2 / n * (F * τ).trace.re := mul_le_mul_of_nonneg_right hc h2
  have key : (N * measChannel F τ).trace.re - (N * τ).trace.re ≤
      2 * lam ^ 2 / n * (F * τ).trace.re := by linarith
  have e : 1 / (n : ℝ) * (numberOp ψ n * measChannel F τ).trace.re -
      1 / (n : ℝ) * (numberOp ψ n * τ).trace.re =
      1 / n * ((N * measChannel F τ).trace.re - (N * τ).trace.re) := by ring
  rw [e]
  calc 1 / (n : ℝ) * ((N * measChannel F τ).trace.re - (N * τ).trace.re)
      ≤ 1 / n * (2 * lam ^ 2 / n * (F * τ).trace.re) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 2 * lam ^ 2 / (n : ℝ) ^ 2 * (F * τ).trace.re := by field_simp
