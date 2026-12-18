-- Prove2me | solution 1 for OnlineShadow.LogRate.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:49:22.585683+00:00
-- url     : https://prove2.me/submissions/9f739a73-3cad-4de1-8c38-efec68577a56

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_74.hex_4f.Def_ShadowTomography_UpperBound_IsEffect
import Definitions.hex_31.hex_aa.Def_OnlineShadow_LogRate_gibbs
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Theorems.hex_6d.hex_dc.Thm_QAlgorithms_Papers_Independent_Intakethird100_P51_goldenThompson
import Definitions.hex_c2.hex_f0.Def_OnlineShadow_LogRate_alg1Run
import Definitions.hex_78.hex_d5.Def_OnlineShadow_LogRate_alg1Bad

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
theorem MMWAux.mmw {d : ℕ} (hd : 1 ≤ d) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (M : ℕ)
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

namespace L44Aux

open OnlineShadow.LogRate ChiAux MMWAux

variable {d : ℕ}

/-- A step is good: it is not a bad outcome. -/
def Good (ρ : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) (x : Alg1Step d) : Prop :=
  ¬ ((IsLowTest ρ x.obs x.thr ε ∧ x.flag = true) ∨ (IsHighTest ρ x.obs x.thr ∧ x.flag = false))

lemma gibbs_density' [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    WildeQIT.IsDensityOperator (gibbs H) := by
  set T := cfc Real.exp (-H) with hT
  have hreal : T.trace = ((T.trace.re : ℝ) : ℂ) := trace_exp_real hH.neg
  set Z := T.trace.re with hZ
  have hpos : 0 < Z := trace_exp_pos hH.neg
  show WildeQIT.IsDensityOperator ((T.trace)⁻¹ • T)
  rw [hreal]
  refine ⟨(exp_psd hH.neg).smul ?_, ?_⟩
  · rw [← Complex.ofReal_inv]; exact_mod_cast (inv_pos.mpr hpos).le
  · rw [Matrix.trace_smul, hreal, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

lemma tr_effect_bounds {A σ : Matrix (Fin d) (Fin d) ℂ} (hA : ShadowTomography.UpperBound.IsEffect A)
    (hσ : WildeQIT.IsDensityOperator σ) : 0 ≤ (A * σ).trace.re ∧ (A * σ).trace.re ≤ 1 := by
  refine ⟨trace_mul_psd hA.1 hσ.1, ?_⟩
  have h := trace_mul_psd hA.2 hσ.1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hσ.2, Complex.one_re] at h
  linarith

lemma tr_compl {A ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : WildeQIT.IsDensityOperator ρ) :
    ((1 - A) * ρ).trace.re = 1 - (A * ρ).trace.re := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hρ.2, Complex.one_re]


lemma pass_spec (n K : ℕ) (ε lam : ℝ) (hε : 0 < ε) {N : ℕ} (ω : Fin N → Bool)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : ShadowTomography.UpperBound.IsEffect A)
    (st : Alg1State d n) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hν0 : 0 ≤ (A * gibbs st.H).trace.re) (hν1 : (A * gibbs st.H).trace.re ≤ 1) :
    (alg1Pass n K ε lam ω A st).1.transcript = st.transcript ∧
    (∀ x ∈ st.steps, x ∈ (alg1Pass n K ε lam ω A st).1.steps) ∧
    (alg1Pass n K ε lam ω A st).2.2 = (A * gibbs st.H).trace.re ∧
    ((∀ x ∈ (alg1Pass n K ε lam ω A st).1.steps, Good ρ ε x) →
      ((alg1Pass n K ε lam ω A st).2.1 = true ∧ (alg1Pass n K ε lam ω A st).1.H = st.H ∧
        (alg1Pass n K ε lam ω A st).1.nmstk = st.nmstk ∧
        (alg1Pass n K ε lam ω A st).1.failed = st.failed ∧
        |(A * gibbs st.H).trace.re - (A * ρ).trace.re| < ε) ∨
      ((alg1Pass n K ε lam ω A st).2.1 = false ∧ ∃ s' : ℝ, (s' = 1 ∨ s' = -1) ∧
        (alg1Pass n K ε lam ω A st).1.H = st.H + (((ε / 8 : ℝ)) : ℂ) • ((s' : ℂ) • A) ∧
        (alg1Pass n K ε lam ω A st).1.nmstk = st.nmstk + 1 ∧
        (alg1Pass n K ε lam ω A st).1.failed = (st.failed || decide (st.nmstk + 1 = K)) ∧
        ε / 2 < (((s' : ℂ) • A) * gibbs st.H).trace.re - (((s' : ℂ) • A) * ρ).trace.re ∧
        ε ≤ 4 / 3)) := by
  have hAρ := tr_effect_bounds hA hρ
  have hc := tr_compl (A := A) hρ
  set ν := (A * gibbs st.H).trace.re with hν
  by_cases c1 : ν ≤ 1 - 3 * ε / 4
  · cases hb1 : alg1Bit ω st.ptr
    · by_cases c2 : 3 * ε / 4 ≤ ν
      · cases hb2 : alg1Bit ω (st.ptr + 1)
        · -- both tests pass
          have hP : ∀ x, x ∈ (alg1Pass n K ε lam ω A st).1.steps ↔
              x ∈ st.steps ∨ x = ⟨A, ν + 3 * ε / 4, false⟩ ∨
                x = ⟨1 - A, 1 - ν + 3 * ε / 4, false⟩ := by
            intro x; simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2]
          refine ⟨by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2],
            fun x hx => (hP x).mpr (Or.inl hx),
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2], fun hgood => Or.inl ⟨
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2],
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2],
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2],
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2], ?_⟩⟩
          have g1 := hgood _ ((hP _).mpr (Or.inr (Or.inl rfl)))
          have g2 := hgood _ ((hP _).mpr (Or.inr (Or.inr rfl)))
          have h1 : ¬ (ν + 3 * ε / 4 < (A * ρ).trace.re) := fun hh => g1 (Or.inr ⟨hh, rfl⟩)
          have h2 : ¬ (1 - ν + 3 * ε / 4 < ((1 - A) * ρ).trace.re) := fun hh =>
            g2 (Or.inr ⟨hh, rfl⟩)
          push Not at h1 h2
          rw [hc] at h2
          rw [abs_lt]; constructor <;> linarith
        · -- second test flags
          have hP : ∀ x, x ∈ (alg1Pass n K ε lam ω A st).1.steps ↔
              x ∈ st.steps ∨ x = ⟨A, ν + 3 * ε / 4, false⟩ ∨
                x = ⟨1 - A, 1 - ν + 3 * ε / 4, true⟩ := by
            intro x; simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2]
          refine ⟨by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2],
            fun x hx => (hP x).mpr (Or.inl hx),
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2], fun hgood => Or.inr ⟨
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2], 1, Or.inl rfl,
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2],
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2],
            by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2, hb2], ?_, by linarith⟩⟩
          have g2 := hgood _ ((hP _).mpr (Or.inr (Or.inr rfl)))
          have h2 : ¬ (((1 - A) * ρ).trace.re ≤ 1 - ν + 3 * ε / 4 - ε / 4) := fun hh =>
            g2 (Or.inl ⟨hh, rfl⟩)
          push Not at h2
          rw [hc] at h2
          simp only [Complex.ofReal_one, one_smul]
          rw [← hν]
          linarith
      · -- first test passes, second skipped
        have hP : ∀ x, x ∈ (alg1Pass n K ε lam ω A st).1.steps ↔
            x ∈ st.steps ∨ x = ⟨A, ν + 3 * ε / 4, false⟩ := by
          intro x; simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2]
        refine ⟨by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2],
          fun x hx => (hP x).mpr (Or.inl hx),
          by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2], fun hgood => Or.inl ⟨
          by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, hb1, c2], ?_⟩⟩
        have g1 := hgood _ ((hP _).mpr (Or.inr rfl))
        have h1 : ¬ (ν + 3 * ε / 4 < (A * ρ).trace.re) := fun hh => g1 (Or.inr ⟨hh, rfl⟩)
        push Not at h1 c2
        rw [abs_lt]; constructor <;> linarith
    · -- first test flags
      have hP : ∀ x, x ∈ (alg1Pass n K ε lam ω A st).1.steps ↔
          x ∈ st.steps ∨ x = ⟨A, ν + 3 * ε / 4, true⟩ := by
        intro x; simp [alg1Pass, alg1Measure, ← hν, c1, hb1]
      refine ⟨by simp [alg1Pass, alg1Measure, ← hν, c1, hb1],
        fun x hx => (hP x).mpr (Or.inl hx),
        by simp [alg1Pass, alg1Measure, ← hν, c1, hb1], fun hgood => Or.inr ⟨
        by simp [alg1Pass, alg1Measure, ← hν, c1, hb1], -1, Or.inr rfl,
        by simp [alg1Pass, alg1Measure, ← hν, c1, hb1],
        by simp [alg1Pass, alg1Measure, ← hν, c1, hb1],
        by simp [alg1Pass, alg1Measure, ← hν, c1, hb1], ?_, by linarith⟩⟩
      have g1 := hgood _ ((hP _).mpr (Or.inr rfl))
      have h1 : ¬ ((A * ρ).trace.re ≤ ν + 3 * ε / 4 - ε / 4) := fun hh => g1 (Or.inl ⟨hh, rfl⟩)
      push Not at h1
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Matrix.neg_mul,
        Matrix.trace_neg, Complex.neg_re]
      rw [← hν]
      linarith
  · -- first test skipped
    by_cases c2 : 3 * ε / 4 ≤ ν
    · cases hb2 : alg1Bit ω st.ptr
      · have hP : ∀ x, x ∈ (alg1Pass n K ε lam ω A st).1.steps ↔
            x ∈ st.steps ∨ x = ⟨1 - A, 1 - ν + 3 * ε / 4, false⟩ := by
          intro x; simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2]
        refine ⟨by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2],
          fun x hx => (hP x).mpr (Or.inl hx),
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2], fun hgood => Or.inl ⟨
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2], ?_⟩⟩
        have g2 := hgood _ ((hP _).mpr (Or.inr rfl))
        have h2 : ¬ (1 - ν + 3 * ε / 4 < ((1 - A) * ρ).trace.re) := fun hh =>
          g2 (Or.inr ⟨hh, rfl⟩)
        push Not at h2
        rw [hc] at h2
        push Not at c1
        rw [abs_lt]; constructor <;> linarith
      · have hP : ∀ x, x ∈ (alg1Pass n K ε lam ω A st).1.steps ↔
            x ∈ st.steps ∨ x = ⟨1 - A, 1 - ν + 3 * ε / 4, true⟩ := by
          intro x; simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2]
        refine ⟨by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2],
          fun x hx => (hP x).mpr (Or.inl hx),
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2], fun hgood => Or.inr ⟨
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2], 1, Or.inl rfl,
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2],
          by simp [alg1Pass, alg1Measure, ← hν, c1, c2, hb2], ?_, by linarith⟩⟩
        have g2 := hgood _ ((hP _).mpr (Or.inr rfl))
        have h2 : ¬ (((1 - A) * ρ).trace.re ≤ 1 - ν + 3 * ε / 4 - ε / 4) := fun hh =>
          g2 (Or.inl ⟨hh, rfl⟩)
        push Not at h2
        rw [hc] at h2
        simp only [Complex.ofReal_one, one_smul]
        rw [← hν]
        linarith
    · -- both skipped
      refine ⟨by simp [alg1Pass, ← hν, c1, c2], fun x hx => by simp [alg1Pass, ← hν, c1, c2, hx],
        by simp [alg1Pass, ← hν, c1, c2], fun _ => Or.inl ⟨by simp [alg1Pass, ← hν, c1, c2],
        by simp [alg1Pass, ← hν, c1, c2], by simp [alg1Pass, ← hν, c1, c2],
        by simp [alg1Pass, ← hν, c1, c2], ?_⟩⟩
      push Not at c1 c2
      rw [abs_lt]; constructor <;> linarith


lemma pass_mono (n K : ℕ) (ε lam : ℝ) {N : ℕ} (ω : Fin N → Bool)
    (A : Matrix (Fin d) (Fin d) ℂ) (st : Alg1State d n) :
    (∀ x ∈ st.steps, x ∈ (alg1Pass n K ε lam ω A st).1.steps) ∧
    (alg1Pass n K ε lam ω A st).1.transcript = st.transcript := by
  by_cases c1 : (A * gibbs st.H).trace.re ≤ 1 - 3 * ε / 4
  · cases hb1 : alg1Bit ω st.ptr
    · by_cases c2 : 3 * ε / 4 ≤ (A * gibbs st.H).trace.re
      · cases hb2 : alg1Bit ω (st.ptr + 1) <;>
        exact ⟨fun x hx => by simp [alg1Pass, alg1Measure, c1, hb1, c2, hb2, hx],
          by simp [alg1Pass, alg1Measure, c1, hb1, c2, hb2]⟩
      · exact ⟨fun x hx => by simp [alg1Pass, alg1Measure, c1, hb1, c2, hx],
          by simp [alg1Pass, alg1Measure, c1, hb1, c2]⟩
    · exact ⟨fun x hx => by simp [alg1Pass, alg1Measure, c1, hb1, hx],
        by simp [alg1Pass, alg1Measure, c1, hb1]⟩
  · by_cases c2 : 3 * ε / 4 ≤ (A * gibbs st.H).trace.re
    · cases hb2 : alg1Bit ω st.ptr <;>
      exact ⟨fun x hx => by simp [alg1Pass, alg1Measure, c1, c2, hb2, hx],
        by simp [alg1Pass, alg1Measure, c1, c2, hb2]⟩
    · exact ⟨fun x hx => by simp [alg1Pass, alg1Measure, c1, c2, hx],
        by simp [alg1Pass, alg1Measure, c1, c2]⟩

lemma loop_mono (n K : ℕ) (ε lam : ℝ) {N : ℕ} (ω : Fin N → Bool)
    (A : Matrix (Fin d) (Fin d) ℂ) (fuel : ℕ) (st : Alg1State d n) :
    (∀ x ∈ st.steps, x ∈ (alg1Loop n K ε lam ω A fuel st).1.steps) ∧
    (alg1Loop n K ε lam ω A fuel st).1.transcript = st.transcript := by
  induction fuel generalizing st with
  | zero => simp [alg1Loop]
  | succ f ih =>
    obtain ⟨h1, h2⟩ := pass_mono n K ε lam ω A st
    simp only [alg1Loop]
    split_ifs
    · exact ⟨h1, h2⟩
    · obtain ⟨h3, h4⟩ := ih (alg1Pass n K ε lam ω A st).1
      exact ⟨fun x hx => h3 x (h1 x hx), h4.trans h2⟩

lemma round_mono (n K : ℕ) (ε lam : ℝ) (adv : Adversary d) {N : ℕ} (ω : Fin N → Bool)
    (st : Alg1State d n) : ∀ x ∈ st.steps, x ∈ (alg1Round n K ε lam adv ω st).steps := by
  intro x hx
  unfold alg1Round
  split_ifs
  · exact hx
  · exact (loop_mono n K ε lam ω _ (K + 1) st).1 x hx


/-! ### Mistake records -/

noncomputable def mA (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (j : ℕ) :
    Matrix (Fin d) (Fin d) ℂ := (ms.getD j (0, 1)).1
noncomputable def mS (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (j : ℕ) : ℝ :=
  (ms.getD j (0, 1)).2
noncomputable def mL (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (j : ℕ) :
    Matrix (Fin d) (Fin d) ℂ := ((mS ms j : ℝ) : ℂ) • mA ms j
noncomputable def mH (ε : ℝ) (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (j : ℕ) :
    Matrix (Fin d) (Fin d) ℂ := (((ε / 8 : ℝ)) : ℂ) • ∑ i ∈ Finset.range j, mL ms i

lemma getD_app_lt (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (x) (j : ℕ) (hj : j < ms.length) :
    (ms ++ [x]).getD j (0, 1) = ms.getD j (0, 1) := by
  rw [List.getD_append _ _ _ _ hj]

lemma getD_app_eq (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (x) :
    (ms ++ [x]).getD ms.length (0, 1) = x := by
  rw [List.getD_append_right _ _ _ _ le_rfl]
  simp

lemma mL_app_lt (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (x) (j : ℕ) (hj : j < ms.length) :
    mL (ms ++ [x]) j = mL ms j := by
  simp only [mL, mA, mS, getD_app_lt ms x j hj]

lemma mH_app_le (ε : ℝ) (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (x) (j : ℕ)
    (hj : j ≤ ms.length) : mH ε (ms ++ [x]) j = mH ε ms j := by
  simp only [mH]
  congr 1
  exact Finset.sum_congr rfl fun i hi => mL_app_lt ms x i (by
    have := Finset.mem_range.mp hi; omega)

lemma mH_app_succ (ε : ℝ) (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (x) :
    mH ε (ms ++ [x]) (ms.length + 1) =
      mH ε ms ms.length + (((ε / 8 : ℝ)) : ℂ) • (((x.2 : ℝ) : ℂ) • x.1) := by
  simp only [mH]
  rw [Finset.sum_range_succ, smul_add]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun i hi => mL_app_lt ms x i (Finset.mem_range.mp hi)
  · simp only [mL, mA, mS, getD_app_eq]

/-- The run invariant. -/
structure MInv {n : ℕ} (ε : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) (st : Alg1State d n)
    (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) : Prop where
  H : st.H = mH ε ms ms.length
  nm : st.nmstk = ms.length
  eff : ∀ i < ms.length, ShadowTomography.UpperBound.IsEffect (mA ms i) ∧
    (mS ms i = 1 ∨ mS ms i = -1)
  mis : ∀ i < ms.length,
    ε / 2 < (mL ms i * gibbs (mH ε ms i)).trace.re - (mL ms i * ρ).trace.re
  small : ms ≠ [] → ε ≤ 4 / 3
  nf : st.failed = false
  acc : ∀ p ∈ st.transcript, |p.2 - (p.1 * ρ).trace.re| < ε

lemma mH_herm (ε : ℝ) (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (j : ℕ)
    (heff : ∀ i < j, ShadowTomography.UpperBound.IsEffect (mA ms i)) :
    (mH ε ms j).IsHermitian := by
  have hrs : ∀ (r : ℝ) (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian →
      (((r : ℝ) : ℂ) • X).IsHermitian := by
    intro r X hX
    rw [Matrix.IsHermitian, conjTranspose_smul, hX.eq, Complex.star_def, Complex.conj_ofReal]
  apply hrs
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi => heff i (by omega)).add (hrs _ _ (heff k (by omega)).1.1)

/-- The mistake bound from the MMW regret. -/
lemma mistakes_lt (K : ℕ) (hK : 1 ≤ K) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (hCK : 22 * Real.log d / ε ^ 2 ≤ (K : ℝ)) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ))
    (heff : ∀ i < ms.length, ShadowTomography.UpperBound.IsEffect (mA ms i) ∧
      (mS ms i = 1 ∨ mS ms i = -1))
    (hmis : ∀ i < ms.length,
      ε / 2 < (mL ms i * gibbs (mH ε ms i)).trace.re - (mL ms i * ρ).trace.re)
    (hsmall : ms ≠ [] → ε ≤ 4 / 3) : ms.length < K := by
  by_cases h0 : ms = []
  · rw [h0]; simp; omega
  have hε43 := hsmall h0
  set M := ms.length with hM
  have hM0 : 0 < M := List.length_pos_iff.mpr h0
  have hη : 0 < ε / 8 := by positivity
  have hη1 : ε / 8 ≤ 1 := by linarith
  have hmmw := MMWAux.mmw hd (ε / 8) hη hη1 M (mA ms) (fun j hj => (heff j hj).1) (mS ms)
    (fun j hj => (heff j hj).2) ρ hρ
  simp only at hmmw
  obtain ⟨h1, h2⟩ := hmmw
  have hlow : (M : ℝ) * (ε / 2) < ∑ j ∈ Finset.range M,
      (((mS ms j : ℝ) : ℂ) • mA ms j * (gibbs ((((ε / 8 : ℝ)) : ℂ) • ∑ i ∈ Finset.range j,
        ((mS ms i : ℝ) : ℂ) • mA ms i) - ρ)).trace.re := by
    have : ∑ _j ∈ Finset.range M, ε / 2 < ∑ j ∈ Finset.range M,
        (((mS ms j : ℝ) : ℂ) • mA ms j * (gibbs ((((ε / 8 : ℝ)) : ℂ) • ∑ i ∈ Finset.range j,
          ((mS ms i : ℝ) : ℂ) • mA ms i) - ρ)).trace.re := by
      apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hM0.ne')
      intro j hj
      have := hmis j (Finset.mem_range.mp hj)
      simp only [mL, mH] at this
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      exact this
    simpa [mul_comm] using this
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have key : (M : ℝ) * (ε / 2) < ε / 8 * M + Real.log d / (ε / 8) := by linarith
  have hK' : (M : ℝ) < K := by
    have e1 : Real.log d / (ε / 8) = 8 * Real.log d / ε := by field_simp
    rw [e1] at key
    have h3 : (M : ℝ) * (3 * ε / 8) < 8 * Real.log d / ε := by linarith
    have h4 : (M : ℝ) < 64 / 3 * (Real.log d / ε ^ 2) := by
      have : (M : ℝ) * (3 * ε / 8) * (8 / (3 * ε)) < 8 * Real.log d / ε * (8 / (3 * ε)) :=
        mul_lt_mul_of_pos_right h3 (by positivity)
      have e2 : (M : ℝ) * (3 * ε / 8) * (8 / (3 * ε)) = M := by field_simp
      have e3 : 8 * Real.log d / ε * (8 / (3 * ε)) = 64 / 3 * (Real.log d / ε ^ 2) := by
        field_simp; ring
      linarith
    have h5 : Real.log d / ε ^ 2 ≤ (K : ℝ) / 22 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 22)]
      have : 22 * Real.log d / ε ^ 2 = Real.log d / ε ^ 2 * 22 := by ring
      linarith
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    nlinarith
  exact_mod_cast hK'


section Inv

variable (n K : ℕ) (ε lam : ℝ) (hε : 0 < ε) (hK : 1 ≤ K) (hd : 1 ≤ d)
  (hCK : 22 * Real.log d / ε ^ 2 ≤ (K : ℝ)) (ρ : Matrix (Fin d) (Fin d) ℂ)
  (hρ : WildeQIT.IsDensityOperator ρ)

include hε hK hd hCK hρ in
lemma pass_inv {N : ℕ} (ω : Fin N → Bool) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ShadowTomography.UpperBound.IsEffect A) (st : Alg1State d n)
    (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (hI : MInv ε ρ st ms)
    (hgood : ∀ x ∈ (alg1Pass n K ε lam ω A st).1.steps, Good ρ ε x) :
    ((alg1Pass n K ε lam ω A st).2.1 = true ∧ MInv ε ρ (alg1Pass n K ε lam ω A st).1 ms ∧
      |(alg1Pass n K ε lam ω A st).2.2 - (A * ρ).trace.re| < ε) ∨
    ((alg1Pass n K ε lam ω A st).2.1 = false ∧
      ∃ x, MInv ε ρ (alg1Pass n K ε lam ω A st).1 (ms ++ [x])) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hHh : st.H.IsHermitian := by
    rw [hI.H]; exact mH_herm ε ms _ fun i hi => (hI.eff i hi).1
  have hg := gibbs_density' hHh
  have hν := tr_effect_bounds hA hg
  obtain ⟨htr, _, hνeq, hspec⟩ := pass_spec n K ε lam hε ω A hA st ρ hρ hν.1 hν.2
  rcases hspec hgood with ⟨hnf, hH, hnm, hfl, hacc⟩ | ⟨hf, s', hs', hH, hnm, hfl, hmis, hsm⟩
  · left
    refine ⟨hnf, ⟨?_, ?_, hI.eff, hI.mis, hI.small, ?_, ?_⟩, ?_⟩
    · rw [hH]; exact hI.H
    · rw [hnm]; exact hI.nm
    · rw [hfl]; exact hI.nf
    · rw [htr]; exact hI.acc
    · rw [hνeq]; exact hacc
  · right
    refine ⟨hf, (A, s'), ?_⟩
    have hlen : (ms ++ [(A, s')]).length = ms.length + 1 := by simp
    have heff' : ∀ i < (ms ++ [(A, s')]).length,
        ShadowTomography.UpperBound.IsEffect (mA (ms ++ [(A, s')]) i) ∧
          (mS (ms ++ [(A, s')]) i = 1 ∨ mS (ms ++ [(A, s')]) i = -1) := by
      intro i hi
      rw [hlen] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · simp only [mA, mS, getD_app_lt ms _ i hi]; exact hI.eff i hi
      · subst hi; simp only [mA, mS, getD_app_eq]; exact ⟨hA, hs'⟩
    have hmis' : ∀ i < (ms ++ [(A, s')]).length,
        ε / 2 < (mL (ms ++ [(A, s')]) i * gibbs (mH ε (ms ++ [(A, s')]) i)).trace.re -
          (mL (ms ++ [(A, s')]) i * ρ).trace.re := by
      intro i hi
      rw [hlen] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · rw [mL_app_lt ms _ i hi, mH_app_le ε ms _ i hi.le]; exact hI.mis i hi
      · subst hi
        rw [mH_app_le ε ms _ _ le_rfl, ← hI.H]
        simp only [mL, mA, mS, getD_app_eq]
        exact hmis
    have hsmall' : (ms ++ [(A, s')]) ≠ [] → ε ≤ 4 / 3 := fun _ => hsm
    have hlt := mistakes_lt K hK hd ε hε hCK ρ hρ _ heff' hmis' hsmall'
    rw [hlen] at hlt
    refine ⟨?_, ?_, heff', hmis', hsmall', ?_, ?_⟩
    · rw [hH, hlen, mH_app_succ, ← hI.H]
    · rw [hnm, hlen, hI.nm]
    · rw [hfl, hI.nf, hI.nm]
      simp only [Bool.false_or, decide_eq_false_iff_not]
      omega
    · rw [htr]; exact hI.acc

include hε hK hd hCK hρ in
lemma loop_inv {N : ℕ} (ω : Fin N → Bool) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : ShadowTomography.UpperBound.IsEffect A) (fuel : ℕ) :
    ∀ (st : Alg1State d n) (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)), MInv ε ρ st ms →
      K + 1 ≤ ms.length + fuel →
      (∀ x ∈ (alg1Loop n K ε lam ω A fuel st).1.steps, Good ρ ε x) →
      ∃ ms', MInv ε ρ (alg1Loop n K ε lam ω A fuel st).1 ms' ∧
        |(alg1Loop n K ε lam ω A fuel st).2 - (A * ρ).trace.re| < ε := by
  induction fuel with
  | zero =>
    intro st ms hI hfuel _
    have := mistakes_lt K hK hd ε hε hCK ρ hρ ms hI.eff hI.mis hI.small
    omega
  | succ f ih =>
    intro st ms hI hfuel hgood
    have hgoodP : ∀ x ∈ (alg1Pass n K ε lam ω A st).1.steps, Good ρ ε x := by
      intro x hx
      apply hgood
      simp only [alg1Loop]
      split_ifs
      · exact hx
      · exact (loop_mono n K ε lam ω A f _).1 x hx
    rcases pass_inv n K ε lam hε hK hd hCK ρ hρ ω A hA st ms hI hgoodP with
      ⟨hnf, hI', hacc⟩ | ⟨hf, x, hI'⟩
    · refine ⟨ms, ?_, ?_⟩
      · simp only [alg1Loop, hnf, Bool.true_or, if_true]; exact hI'
      · simp only [alg1Loop, hnf, Bool.true_or, if_true]; exact hacc
    · have hcond : ((alg1Pass n K ε lam ω A st).2.1 ||
          (alg1Pass n K ε lam ω A st).1.failed) = false := by
        rw [hf, hI'.nf]; rfl
      have hrec : alg1Loop n K ε lam ω A (f + 1) st =
          alg1Loop n K ε lam ω A f (alg1Pass n K ε lam ω A st).1 := by
        simp only [alg1Loop, hcond, Bool.false_eq_true, if_false]
      rw [hrec] at hgood ⊢
      exact ih _ _ hI' (by simp; omega) hgood

include hε hK hd hCK hρ in
lemma round_inv (adv : Adversary d) {N : ℕ} (ω : Fin N → Bool) (st : Alg1State d n)
    (ms : List (Matrix (Fin d) (Fin d) ℂ × ℝ)) (hI : MInv ε ρ st ms)
    (hgood : ∀ x ∈ (alg1Round n K ε lam adv ω st).steps, Good ρ ε x) :
    ∃ ms', MInv ε ρ (alg1Round n K ε lam adv ω st) ms' ∧
      (alg1Round n K ε lam adv ω st).transcript.length = st.transcript.length + 1 := by
  set A := adv.obs st.transcript with hAdef
  have hA : ShadowTomography.UpperBound.IsEffect A := adv.isEffect _
  have hround : alg1Round n K ε lam adv ω st =
      { (alg1Loop n K ε lam ω A (K + 1) st).1 with
        transcript := (alg1Loop n K ε lam ω A (K + 1) st).1.transcript ++
          [(A, if (alg1Loop n K ε lam ω A (K + 1) st).1.failed then 1 / 2
            else (alg1Loop n K ε lam ω A (K + 1) st).2)] } := by
    simp only [alg1Round, hI.nf, Bool.false_eq_true, if_false, hAdef]
  rw [hround] at hgood ⊢
  obtain ⟨ms', hI', hacc⟩ := loop_inv n K ε lam hε hK hd hCK ρ hρ ω A hA (K + 1) st ms hI
    (by omega) hgood
  have htr := (loop_mono n K ε lam ω A (K + 1) st).2
  refine ⟨ms', ⟨hI'.H, hI'.nm, hI'.eff, hI'.mis, hI'.small, hI'.nf, ?_⟩, ?_⟩
  · intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | hp
    · exact hI'.acc p hp
    · rw [hp, hI'.nf]; simpa using hacc
  · simp [htr]

end Inv

end L44Aux

open OnlineShadow.LogRate L44Aux in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d n m K : ℕ) (ε lam : ℝ), 0 < ε → 1 ≤ K → C * Real.log d / ε ^ 2 ≤ (K : ℝ) →
        ∀ (ρ : Matrix (Fin d) (Fin d) ℂ), WildeQIT.IsDensityOperator ρ →
        ∀ (adv : Adversary d) (ω : Fin (2 * (m + K)) → Bool),
          ¬ alg1Bad n m K ε lam adv ρ ω →
          ∀ t < m, |alg1Out n m K ε lam adv ω t - (alg1Obs n m K ε lam adv ω t * ρ).trace.re| < ε := by
  refine ⟨22, by norm_num, ?_⟩
  intro d n m K ε lam hε hK hCK ρ hρ adv ω hbad t ht
  have hd : 1 ≤ d := by
    by_contra h
    push Not at h
    have h0 : d = 0 := by omega
    subst h0
    have := hρ.2
    simp [Matrix.trace] at this
  set f : Alg1State d n → ℕ → Alg1State d n := fun st _ => alg1Round n K ε lam adv ω st with hf
  set init : Alg1State d n := ⟨0, 0, false, 0, 1, [], []⟩ with hinit
  set g : ℕ → Alg1State d n := fun k => (List.range k).foldl f init with hg
  have hgs : ∀ k, g (k + 1) = alg1Round n K ε lam adv ω (g k) := by
    intro k
    simp only [hg, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hf]
  have hrun : alg1Run n m K ε lam adv ω = g m := rfl
  have hgood : ∀ x ∈ (g m).steps, Good ρ ε x := by
    intro x hx hx'
    exact hbad ⟨x, by rw [hrun]; exact hx, hx'⟩
  have hmono : ∀ k j, k ≤ j → ∀ x ∈ (g k).steps, x ∈ (g j).steps := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => exact fun x hx => hx
    | succ j hkj ih =>
      intro x hx
      rw [hgs]
      exact round_mono n K ε lam adv ω _ x (ih x hx)
  have hinv : ∀ k ≤ m, ∃ ms, MInv ε ρ (g k) ms ∧ (g k).transcript.length = k := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], ⟨?_, rfl, fun i hi => by simp at hi, fun i hi => by simp at hi,
        fun h => absurd rfl h, rfl, fun p hp => by simp [hg, hinit] at hp⟩, by simp [hg, hinit]⟩
      simp [hg, hinit, mH]
    | succ k ih =>
      intro hk
      obtain ⟨ms, hI, hlen⟩ := ih (by omega)
      have hgood' : ∀ x ∈ (alg1Round n K ε lam adv ω (g k)).steps, Good ρ ε x := by
        intro x hx
        apply hgood
        apply hmono (k + 1) m hk
        rw [hgs]
        exact hx
      obtain ⟨ms', hI', hlen'⟩ := round_inv n K ε lam hε hK hd hCK ρ hρ adv ω (g k) ms hI hgood'
      refine ⟨ms', ?_, ?_⟩
      · rw [hgs]; exact hI'
      · rw [hgs, hlen', hlen]
  obtain ⟨ms, hI, hlen⟩ := hinv m le_rfl
  have htl : t < (g m).transcript.length := by rw [hlen]; exact ht
  have hmem : (g m).transcript[t] ∈ (g m).transcript := List.getElem_mem htl
  have hacc := hI.acc _ hmem
  have e1 : alg1Out n m K ε lam adv ω t = ((g m).transcript[t]).2 := by
    simp only [alg1Out, hrun, List.getD_eq_getElem _ _ htl]
  have e2 : alg1Obs n m K ε lam adv ω t = ((g m).transcript[t]).1 := by
    simp only [alg1Obs, hrun, List.getD_eq_getElem _ _ htl]
  rw [e1, e2]
  exact hacc
