-- Prove2me | solution 1 for OnlineShadow.LogRate.mmw_regret
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:38:09.152806+00:00
-- url     : https://prove2.me/submissions/3923f1a8-0de5-4efd-b261-c3f04b84da8c

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_74.hex_4f.Def_ShadowTomography_UpperBound_IsEffect
import Definitions.hex_31.hex_aa.Def_OnlineShadow_LogRate_gibbs
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Theorems.hex_6d.hex_dc.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_goldenThompson

open Matrix
open scoped ComplexOrder MatrixOrder

set_option autoImplicit false
set_option linter.unusedSectionVars false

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

namespace MMWAux

open ChiAux

variable {d : Type} [Fintype d] [DecidableEq d]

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


lemma herm_spec {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∃ U : Matrix d d ℂ, U ∈ unitaryGroup d ℂ ∧ ∃ E : d → ℝ, H = cd U (fun i => (E i : ℂ)) := by
  refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
  have := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

/-- `exp` agrees with the continuous functional calculus on Hermitian matrices. -/
lemma exp_eq_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    NormedSpace.exp H = cfc Real.exp H := by
  obtain ⟨U, hU, E, rfl⟩ := herm_spec hH
  rw [cd_exp hU, cfc_cd hU]
  congr 1
  funext i
  rw [← Complex.ofReal_exp]

/-- `Re Tr(e^H) > 0`. -/
lemma trace_exp_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    0 < (cfc Real.exp H).trace.re := by
  obtain ⟨U, hU, E, rfl⟩ := herm_spec hH
  rw [cfc_cd hU, cd_trace hU, Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

lemma trace_exp_real {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (cfc Real.exp H).trace = (((cfc Real.exp H).trace.re : ℝ) : ℂ) := by
  obtain ⟨U, hU, E, rfl⟩ := herm_spec hH
  rw [cfc_cd hU, cd_trace hU]
  push_cast
  simp

lemma exp_psd {H : Matrix d d ℂ} (hH : H.IsHermitian) : (cfc Real.exp H).PosSemidef := by
  obtain ⟨U, hU, E, rfl⟩ := herm_spec hH
  rw [cfc_cd hU, ← Matrix.nonneg_iff_posSemidef]
  exact cd_nonneg U _ fun i => (Real.exp_pos _).le

/-- Gibbs variational lower bound: `log Tr e^X ≥ Tr(ρ X)`. -/
lemma log_trace_exp_ge [Nonempty d] {X : Matrix d d ℂ} (hX : X.IsHermitian) (ρ : Matrix d d ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) :
    (ρ * X).trace.re ≤ Real.log (cfc Real.exp X).trace.re := by
  obtain ⟨U, hU, x, hx⟩ := herm_spec hX
  set q : d → ℝ := fun k => ((Uᴴ * ρ * U) k k).re with hq
  have hK : (Uᴴ * ρ * U).PosSemidef := by
    have := hρ.1.conjTranspose_mul_mul_same U
    simpa using this
  have hq0 : ∀ k, 0 ≤ q k := fun k => (Complex.nonneg_iff.mp hK.diag_nonneg).1
  have hqs : ∑ k, q k = 1 := by
    have h := congrArg Complex.re (show (Uᴴ * ρ * U).trace = 1 by
      rw [Matrix.trace_mul_cycle, unitary_mul_conj hU, Matrix.one_mul, hρ.2])
    rw [Matrix.trace, Complex.re_sum] at h
    simpa [hq] using h
  have hq1 : ∀ k, q k ≤ 1 := fun k => by
    rw [← hqs]; exact Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ k)
  have htr : (ρ * X).trace.re = ∑ k, q k * x k := by
    rw [hx]
    unfold cd
    have : (ρ * (U * diagonal (fun i => (x i : ℂ)) * Uᴴ)).trace =
        ((Uᴴ * ρ * U) * diagonal (fun i => (x i : ℂ))).trace := by
      rw [show ρ * (U * diagonal (fun i => (x i : ℂ)) * Uᴴ) =
          (ρ * U * diagonal (fun i => (x i : ℂ))) * Uᴴ by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [this]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]
  have hZ : (cfc Real.exp X).trace.re = ∑ k, Real.exp (x k) := by
    rw [hx, cfc_cd hU, cd_trace hU, Complex.re_sum]
    simp only [Complex.ofReal_re]
  rw [htr, hZ, Real.le_log_iff_exp_le (Finset.sum_pos (fun i _ => Real.exp_pos _)
    Finset.univ_nonempty)]
  calc Real.exp (∑ k, q k * x k) ≤ ∑ k, q k * Real.exp (x k) :=
        convexOn_exp.map_sum_le (fun k _ => hq0 k) hqs (fun k _ => Set.mem_univ _)
    _ ≤ ∑ k, Real.exp (x k) := Finset.sum_le_sum fun k _ => by
        have := Real.exp_pos (x k)
        nlinarith [hq1 k]

lemma exp_le_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg])
  rw [abs_le] at h
  nlinarith [h.2]

/-- Operator bound `e^{-ηL} ⪯ 1 − ηL + η²A` for `L = ±A`, `A` an effect. -/
lemma exp_op_bound (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (A : Matrix d d ℂ)
    (hA : ShadowTomography.UpperBound.IsEffect A) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((1 : Matrix d d ℂ) - ((η : ℝ) : ℂ) • ((s : ℂ) • A) + ((η ^ 2 : ℝ) : ℂ) • A -
      cfc Real.exp (-(((η : ℝ) : ℂ) • ((s : ℂ) • A)))).PosSemidef := by
  obtain ⟨W, hW, a, ha⟩ := herm_spec hA.1.1
  have ha0 : ∀ k, 0 ≤ a k := by
    intro k
    have h1 := hA.1.dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, cd_quad_col hW] at h1
    exact_mod_cast h1
  have ha1 : ∀ k, a k ≤ 1 := by
    intro k
    have h1 := hA.2.dotProduct_mulVec_nonneg (W *ᵥ Pi.single k 1)
    rw [ha, ← cd_one W hW, cd_sub, cd_quad_col hW] at h1
    have := (Complex.nonneg_iff.mp h1).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at this
    linarith
  have hL : -(((η : ℝ) : ℂ) • ((s : ℂ) • A)) = cd W (fun k => ((-(η * s * a k) : ℝ) : ℂ)) := by
    rw [ha, cd_smul, cd_smul, cd_neg]
    congr 1; funext k; push_cast; ring
  rw [hL, cfc_cd hW]
  have hR : (1 : Matrix d d ℂ) - ((η : ℝ) : ℂ) • ((s : ℂ) • A) + ((η ^ 2 : ℝ) : ℂ) • A =
      cd W (fun k => ((1 - η * s * a k + η ^ 2 * a k : ℝ) : ℂ)) := by
    rw [ha, ← cd_one W hW, cd_smul, cd_smul, cd_smul, cd_sub, cd_add]
    congr 1; funext k; push_cast; ring
  rw [hR, cd_sub, ← Matrix.nonneg_iff_posSemidef]
  have := cd_nonneg W (fun k => 1 - η * s * a k + η ^ 2 * a k - Real.exp (-(η * s * a k)))
    (fun k => by
      have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
      have habs : |η * s * a k| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_nonneg (ha0 k)]
        have : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
        rw [this, mul_one]
        nlinarith [ha1 k, ha0 k]
      have h1 := exp_le_quad (η * s * a k) habs
      have h2 : (η * s * a k) ^ 2 ≤ η ^ 2 * a k := by
        have : (η * s * a k) ^ 2 = η ^ 2 * (s ^ 2) * (a k) ^ 2 := by ring
        rw [this, hs2, mul_one]
        have : a k ^ 2 ≤ a k := by nlinarith [ha1 k, ha0 k]
        nlinarith [sq_nonneg η]
      linarith)
  convert this using 2
  funext k
  push_cast
  ring

end MMWAux

open OnlineShadow.LogRate ChiAux MMWAux in
theorem solution {d : ℕ} (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (M : ℕ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ j < M, ShadowTomography.UpperBound.IsEffect (A j))
    (s : ℕ → ℝ) (hs : ∀ j < M, s j = 1 ∨ s j = -1)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ) :
    let Lm : ℕ → Matrix (Fin d) (Fin d) ℂ := fun j => ((s j : ℝ) : ℂ) • A j
    let ρj : ℕ → Matrix (Fin d) (Fin d) ℂ :=
      fun j => gibbs (((η : ℝ) : ℂ) • ∑ i ∈ Finset.range j, Lm i)
    ∑ j ∈ Finset.range M, (Lm j * (ρj j - ρ)).trace.re ≤
        η * ∑ j ∈ Finset.range M, |(Lm j * ρj j).trace.re| + Real.log d / η ∧
      η * ∑ j ∈ Finset.range M, |(Lm j * ρj j).trace.re| + Real.log d / η ≤
        η * M + Real.log d / η := by
  intro Lm ρj
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hrs : ∀ (r : ℝ) (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian →
      (((r : ℝ) : ℂ) • X).IsHermitian := by
    intro r X hX
    rw [Matrix.IsHermitian, conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]
  have hLh : ∀ j < M, (Lm j).IsHermitian := fun j hj => hrs _ _ (hA j hj).1.1
  set S : ℕ → Matrix (Fin d) (Fin d) ℂ := fun j => ((η : ℝ) : ℂ) • ∑ i ∈ Finset.range j, Lm i
    with hS
  have hSh : ∀ j ≤ M, (S j).IsHermitian := by
    intro j hj
    apply hrs
    induction j with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (ih (by omega)).add (hLh k (by omega))
  set E : ℕ → Matrix (Fin d) (Fin d) ℂ := fun j => cfc Real.exp (-S j) with hE
  set Z : ℕ → ℝ := fun j => (E j).trace.re with hZ
  have hZpos : ∀ j ≤ M, 0 < Z j := fun j hj => trace_exp_pos (hSh j hj).neg
  have hEpsd : ∀ j ≤ M, (E j).PosSemidef := fun j hj => exp_psd (hSh j hj).neg
  have hρj : ∀ j ≤ M, ρj j = (((Z j : ℝ) : ℂ))⁻¹ • E j := by
    intro j hj
    show OnlineShadow.LogRate.gibbs (S j) = _
    unfold OnlineShadow.LogRate.gibbs
    rw [trace_exp_real (hSh j hj).neg]
  set ℓ : ℕ → ℝ := fun j => (Lm j * ρj j).trace.re with hℓ
  set α : ℕ → ℝ := fun j => (A j * E j).trace.re / Z j with hα
  have hℓα : ∀ j < M, ℓ j = s j * α j := by
    intro j hj
    simp only [hℓ, hα]
    rw [hρj j hj.le]
    simp only [Lm, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hα0 : ∀ j < M, 0 ≤ α j := fun j hj =>
    div_nonneg (trace_mul_psd (hA j hj).1 (hEpsd j hj.le)) (hZpos j hj.le).le
  have hα1 : ∀ j < M, α j ≤ 1 := by
    intro j hj
    have h := trace_mul_psd (hA j hj).2 (hEpsd j hj.le)
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
    simp only [hα]
    rw [div_le_one (hZpos j hj.le)]
    simp only [hZ]
    linarith
  have habs : ∀ j < M, |ℓ j| = α j := by
    intro j hj
    rw [hℓα j hj, abs_mul, abs_of_nonneg (hα0 j hj)]
    rcases hs j hj with h | h <;> rw [h] <;> norm_num
  -- the one-step bound
  have hstep : ∀ j < M, Real.log (Z (j + 1)) ≤ Real.log (Z j) - η * ℓ j + η ^ 2 * α j := by
    intro j hj
    have hX := (hSh j hj.le).neg
    have hY : (-(((η : ℝ) : ℂ) • Lm j)).IsHermitian := (hrs _ _ (hLh j hj)).neg
    have hS1 : -S (j + 1) = -S j + -(((η : ℝ) : ℂ) • Lm j) := by
      simp only [hS, Finset.sum_range_succ, smul_add, neg_add]
    have hGT := (QAlgorithms.Papers.Independent.Intakethird100.P51.goldenThompson
      (-S j) (-(((η : ℝ) : ℂ) • Lm j)) hX hY).1
    have hGT' : Z (j + 1) ≤ (E j * cfc Real.exp (-(((η : ℝ) : ℂ) • Lm j))).trace.re := by
      have e1 : Z (j + 1) = (NormedSpace.exp (-S j + -(((η : ℝ) : ℂ) • Lm j))).trace.re := by
        simp only [hZ, hE]
        rw [hS1, exp_eq_cfc (hX.add hY)]
      have e2 : E j * cfc Real.exp (-(((η : ℝ) : ℂ) • Lm j)) =
          NormedSpace.exp (-S j) * NormedSpace.exp (-(((η : ℝ) : ℂ) • Lm j)) := by
        rw [exp_eq_cfc hX, exp_eq_cfc hY]
      rw [e1, e2]
      convert hGT using 4
    have hop := exp_op_bound η hη hη1 (A j) (hA j hj) (s j) (hs j hj)
    have htr := trace_mul_psd hop (hEpsd j hj.le)
    have hcomm : ∀ X : Matrix (Fin d) (Fin d) ℂ, (X * E j).trace = (E j * X).trace :=
      fun X => Matrix.trace_mul_comm _ _
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, hcomm (cfc Real.exp _)] at htr
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul] at htr
    have hZj := hZpos j hj.le
    have hZj1 := hZpos (j + 1) (by omega)
    have key : Z (j + 1) ≤ Z j * (1 - η * ℓ j + η ^ 2 * α j) := by
      have hl : ℓ j * Z j = (Lm j * E j).trace.re := by
        rw [hℓα j hj]
        simp only [hα, Lm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        field_simp
      have ha : α j * Z j = (A j * E j).trace.re := by
        simp only [hα]; field_simp
      have hl' : (Lm j * E j).trace.re = s j * (A j * E j).trace.re := by
        simp only [Lm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hZdef : Z j = (E j).trace.re := rfl
      have hT : (E j * cfc Real.exp (-(((η : ℝ) : ℂ) • Lm j))).trace.re =
          (E j * cfc Real.exp (-(((η : ℝ) : ℂ) • ((s j : ℂ) • A j)))).trace.re := rfl
      calc Z (j + 1) ≤ (E j * cfc Real.exp (-(((η : ℝ) : ℂ) • ((s j : ℂ) • A j)))).trace.re := by
            rw [← hT]; exact hGT'
        _ ≤ (E j).trace.re - η * (s j * (A j * E j).trace.re) + η ^ 2 * (A j * E j).trace.re := by
            linarith
        _ = Z j - η * (ℓ j * Z j) + η ^ 2 * (α j * Z j) := by
            rw [hl, hl', ha, hZdef]
        _ = Z j * (1 - η * ℓ j + η ^ 2 * α j) := by ring
    have hpos : 0 < 1 - η * ℓ j + η ^ 2 * α j := by
      by_contra h
      push Not at h
      nlinarith
    calc Real.log (Z (j + 1)) ≤ Real.log (Z j * (1 - η * ℓ j + η ^ 2 * α j)) :=
          Real.log_le_log hZj1 key
      _ = Real.log (Z j) + Real.log (1 - η * ℓ j + η ^ 2 * α j) :=
          Real.log_mul hZj.ne' hpos.ne'
      _ ≤ Real.log (Z j) + ((1 - η * ℓ j + η ^ 2 * α j) - 1) := by
          linarith [Real.log_le_sub_one_of_pos hpos]
      _ = Real.log (Z j) - η * ℓ j + η ^ 2 * α j := by ring
  -- telescoping
  have htel : ∀ m ≤ M, Real.log (Z m) ≤ Real.log (Z 0) +
      ∑ j ∈ Finset.range m, (-(η * ℓ j) + η ^ 2 * α j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := hstep k (by omega)
      have := ih (by omega)
      linarith
  have hZ0 : Z 0 = d := by
    simp only [hZ, hE, hS, Finset.range_zero, Finset.sum_empty, smul_zero, neg_zero]
    rw [← exp_eq_cfc (Matrix.isHermitian_zero), NormedSpace.exp_zero, Matrix.trace_one]
    simp
  have hlow := log_trace_exp_ge (hSh M le_rfl).neg ρ hρ
  have hlow' : (ρ * -S M).trace.re = -η * ∑ j ∈ Finset.range M, (Lm j * ρ).trace.re := by
    simp only [hS, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_neg,
      Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.neg_re, Complex.re_ofReal_mul,
      Complex.re_sum]
    rw [neg_mul]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.trace_mul_comm]
  have hM := htel M le_rfl
  rw [hZ0] at hM
  have hsplit : ∑ j ∈ Finset.range M, (Lm j * (ρj j - ρ)).trace.re =
      ∑ j ∈ Finset.range M, ℓ j - ∑ j ∈ Finset.range M, (Lm j * ρ).trace.re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hsumabs : ∑ j ∈ Finset.range M, |(Lm j * ρj j).trace.re| =
      ∑ j ∈ Finset.range M, α j :=
    Finset.sum_congr rfl fun j hj => habs j (Finset.mem_range.mp hj)
  have hsum2 : ∑ j ∈ Finset.range M, (-(η * ℓ j) + η ^ 2 * α j) =
      -η * ∑ j ∈ Finset.range M, ℓ j + η ^ 2 * ∑ j ∈ Finset.range M, α j := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum2] at hM
  rw [hlow'] at hlow
  refine ⟨?_, ?_⟩
  · rw [hsplit, hsumabs]
    have key : η * (∑ j ∈ Finset.range M, ℓ j - ∑ j ∈ Finset.range M, (Lm j * ρ).trace.re) ≤
        η * (η * ∑ j ∈ Finset.range M, α j + Real.log d / η) := by
      rw [mul_add, mul_div_cancel₀ _ hη.ne']
      nlinarith
    exact le_of_mul_le_mul_left key hη
  · rw [hsumabs]
    have : ∑ j ∈ Finset.range M, α j ≤ M := by
      calc ∑ j ∈ Finset.range M, α j ≤ ∑ _j ∈ Finset.range M, (1 : ℝ) :=
            Finset.sum_le_sum fun j hj => hα1 j (Finset.mem_range.mp hj)
        _ = M := by simp
    nlinarith
