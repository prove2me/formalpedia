-- Prove2me | solution 1 for PlanckThermal.eq_D7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:20:10.516206+00:00
-- url     : https://prove2.me/submissions/f2a57b05-e942-4888-8970-71d50acfe613

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde
import Theorems.hex_51.hex_34.Thm_PlanckThermal_seminorm_props

open Matrix
open scoped ComplexOrder MatrixOrder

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

/-- The SLD metric of a direction commuting with a full-rank state. -/
lemma sld_commuting {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p c : d → ℝ)
    (hp : ∀ i, 0 < p i) :
    sldMetric (cd U (fun i => (p i : ℂ))) (cd U (fun i => ((p i * c i : ℝ) : ℂ))) =
      ∑ i, p i * c i ^ 2 := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  unfold sldMetric
  rw [dif_pos hH]
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hspec : cd U (fun i => (p i : ℂ)) = (hH.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hH.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hWdef, ← hlamdef]
  rw [← hWdef, ← hlamdef] at hspec
  rw [← hWdef] at hW
  rw [← hlamdef] at hlam
  have hWW : Wᴴ * W = 1 := conj_mul_unitary hW
  have hWW' : W * Wᴴ = 1 := unitary_mul_conj hW
  set Γ := Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * W with hΓ
  have hΛ : Wᴴ * cd U (fun i => (p i : ℂ)) * W = diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    rw [hspec]
    calc Wᴴ * (W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ) * W
        = (Wᴴ * W) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Wᴴ * W) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW, Matrix.one_mul, Matrix.mul_one]
  have hA1 : cd U (fun i => ((p i * c i : ℝ) : ℂ)) =
      cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ)) := by
    rw [cd_mul hU]; congr 1; ext i; push_cast; ring
  have hA2 : cd U (fun i => ((p i * c i : ℝ) : ℂ)) =
      cd U (fun i => ((c i : ℝ) : ℂ)) * cd U (fun i => (p i : ℂ)) := by
    rw [cd_mul hU]; congr 1; ext i; push_cast; ring
  have hB1 : Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W =
      diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ := by
    rw [hA1, ← hΛ, hΓ]
    calc Wᴴ * (cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ))) * W
        = Wᴴ * cd U (fun i => (p i : ℂ)) * (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) * W := by
          rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hB2 : Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W =
      Γ * diagonal (fun i => ((lam i : ℝ) : ℂ)) := by
    rw [hA2, ← hΛ, hΓ]
    calc Wᴴ * (cd U (fun i => ((c i : ℝ) : ℂ)) * cd U (fun i => (p i : ℂ))) * W
        = Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * (W * Wᴴ) * cd U (fun i => (p i : ℂ)) * W := by
          rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  -- termwise identity
  have hterm : ∀ i j, (if lam i + lam j = 0 then (0 : ℝ) else
      2 * ‖(Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j‖ ^ 2 / (lam i + lam j)) =
      lam i * ‖Γ i j‖ ^ 2 := by
    intro i j
    have hne : lam i + lam j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
    rw [if_neg hne]
    have e1 : (Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j = (lam i : ℂ) * Γ i j := by
      rw [hB1, Matrix.diagonal_mul]
    have e2 : (Wᴴ * cd U (fun i => ((p i * c i : ℝ) : ℂ)) * W) i j = Γ i j * (lam j : ℂ) := by
      rw [hB2, Matrix.mul_diagonal]
    by_cases hg : Γ i j = 0
    · rw [e1, hg]; simp
    · have hij : lam i = lam j := by
        have := e1.symm.trans e2
        have h2 : ((lam i : ℂ) - (lam j : ℂ)) * Γ i j = 0 := by linear_combination this
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact_mod_cast sub_eq_zero.mp h3
        · exact absurd h3 hg
      rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hlam i), ← hij]
      have := hlam i
      field_simp
      ring
  simp only [hterm]
  -- Σ_i Σ_j λ_i ‖Γ_ij‖² = Re Tr(Λ Γ Γᴴ) = Σ p c²
  have htrace : (Matrix.trace (diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ * Γᴴ)).re =
      ∑ i, ∑ j, lam i * ‖Γ i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Complex.re_ofReal_mul, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [← htrace]
  have hprod : diagonal (fun i => ((lam i : ℝ) : ℂ)) * Γ * Γᴴ =
      Wᴴ * (cd U (fun i => ((p i * c i * c i : ℝ) : ℂ))) * W := by
    rw [← hΛ, hΓ, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      cd_conjTranspose]
    have hc : (fun i => star ((c i : ℝ) : ℂ)) = fun i => ((c i : ℝ) : ℂ) := by ext i; simp
    rw [hc]
    have : cd U (fun i => ((p i * c i * c i : ℝ) : ℂ)) =
        cd U (fun i => (p i : ℂ)) * cd U (fun i => ((c i : ℝ) : ℂ)) *
          cd U (fun i => ((c i : ℝ) : ℂ)) := by
      rw [cd_mul hU, cd_mul hU]; congr 1; ext i; push_cast; ring
    rw [this]
    calc Wᴴ * cd U (fun i => (p i : ℂ)) * W * (Wᴴ * cd U (fun i => ((c i : ℝ) : ℂ)) * W) *
          (Wᴴ * (cd U (fun i => ((c i : ℝ) : ℂ)) * W))
        = Wᴴ * cd U (fun i => (p i : ℂ)) * (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) *
            (W * Wᴴ) * cd U (fun i => ((c i : ℝ) : ℂ)) * W := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWW']; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hWW', Matrix.one_mul, cd_trace hU, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re]
  ring

lemma matDeriv_cd (U : Matrix d d ℂ) (q : d → ℝ → ℝ) (q' : d → ℝ)
    (h : ∀ k, HasDerivAt (q k) (q' k) 0) :
    matDeriv (fun θ => cd U (fun k => ((q k θ : ℝ) : ℂ))) 0 = cd U (fun k => ((q' k : ℝ) : ℂ)) := by
  ext i j
  unfold matDeriv
  rw [Matrix.of_apply]
  simp only [cd_apply]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  exact (((h k).ofReal_comp).const_mul (U i k)).mul_const (star (U j k))

lemma qfi_ind {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (I : Finset d) :
    qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ)))))
      (cd U (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)))) 0 =
      (∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i) := by
  rw [cfc_cd hU p Real.log, cd_neg]
  obtain ⟨ind, hind⟩ : ∃ ind : d → ℝ, ind = fun i => if i ∈ I then 1 else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)) = fun i => ((ind i : ℝ) : ℂ) by
    rw [hind]]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun θ => ∑ j, p j * Real.exp (-θ * ind j) := ⟨_, rfl⟩
  have hZpos : ∀ θ, 0 < Z θ := by
    intro θ
    rw [hZ]
    have hne : (Finset.univ : Finset d).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      rw [hcon, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    exact Finset.sum_pos (fun j _ => mul_pos (hp j) (Real.exp_pos _)) hne
  have hfam : ∀ θ : ℝ, expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)))
      (cd U (fun i => ((ind i : ℝ) : ℂ))) θ =
      cd U (fun i => ((p i * Real.exp (-θ * ind i) / Z θ : ℝ) : ℂ)) := by
    intro θ
    unfold expFam
    have h1 : cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)) + (θ : ℂ) • cd U (fun i => ((ind i : ℝ) : ℂ)) =
        cd U (fun i => ((-Real.log (p i) + θ * ind i : ℝ) : ℂ)) := by
      rw [cd_smul, cd_add]
      congr 1
      ext i
      push_cast
      ring
    rw [h1, gibbs_cd hU]
    have h2 : ∀ i, Real.exp (-1 * (-Real.log (p i) + θ * ind i)) = p i * Real.exp (-θ * ind i) := by
      intro i
      rw [show -1 * (-Real.log (p i) + θ * ind i) = Real.log (p i) + -θ * ind i by ring,
        Real.exp_add, Real.exp_log (hp i)]
    simp only [h2, hZ]
  unfold qfi
  rw [show expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) (cd U (fun i => ((ind i : ℝ) : ℂ))) =
    fun θ => cd U (fun i => ((p i * Real.exp (-θ * ind i) / Z θ : ℝ) : ℂ)) from funext hfam]
  have hZ0 : Z 0 = 1 := by
    rw [hZ]; simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]; exact hsum
  -- derivative
  have hderZ : HasDerivAt Z (∑ j, p j * (Real.exp (-0 * ind j) * (-1 * ind j))) 0 := by
    rw [hZ]
    apply HasDerivAt.fun_sum
    intro j _
    exact ((((hasDerivAt_id (0 : ℝ)).neg).mul_const (ind j)).exp).const_mul (p j)
  have hderq : ∀ k, HasDerivAt (fun θ => p k * Real.exp (-θ * ind k) / Z θ)
      (p k * (∑ j ∈ I, p j - ind k)) 0 := by
    intro k
    have hnum : HasDerivAt (fun θ => p k * Real.exp (-θ * ind k))
        (p k * (Real.exp (-0 * ind k) * (-1 * ind k))) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).neg).mul_const (ind k)).exp).const_mul (p k)
    refine (hnum.div hderZ (hZpos 0).ne').congr_deriv ?_
    rw [hZ0]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, one_pow, div_one, one_mul]
    have hP : ∑ j, p j * (-1 * ind j) = -(∑ j ∈ I, p j) := by
      have h3 : ∀ j, p j * (-1 * ind j) = -(if j ∈ I then p j else 0) := by
        intro j; rw [hind]; dsimp only; split_ifs <;> ring
      simp only [h3, Finset.sum_neg_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hP]
    ring
  rw [matDeriv_cd U _ _ hderq]
  beta_reduce
  have hq0 : (fun i => ((p i * Real.exp (-(0 : ℝ) * ind i) / Z 0 : ℝ) : ℂ)) = fun i => (p i : ℂ) := by
    ext i
    rw [hZ0]
    simp
  rw [hq0]
  rw [show (fun k => ((p k * (∑ j ∈ I, p j - ind k) : ℝ) : ℂ)) =
    fun k => ((p k * (∑ j ∈ I, p j - ind k) : ℝ) : ℂ) from rfl]
  rw [sld_commuting hU p (fun k => ∑ j ∈ I, p j - ind k) hp]
  -- Σ p_k (P - ind_k)² = P (1 - P)
  have hind2 : ∀ k, ind k ^ 2 = ind k := by
    intro k; rw [hind]; dsimp only; split_ifs <;> norm_num
  have hsumind : ∑ k, p k * ind k = ∑ j ∈ I, p j := by
    rw [hind]
    simp only [mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_mem]
  have : ∀ k, p k * (∑ j ∈ I, p j - ind k) ^ 2 =
      (∑ j ∈ I, p j) ^ 2 * p k - 2 * (∑ j ∈ I, p j) * (p k * ind k) + p k * ind k := by
    intro k
    have h := hind2 k
    calc p k * (∑ j ∈ I, p j - ind k) ^ 2
        = (∑ j ∈ I, p j) ^ 2 * p k - 2 * (∑ j ∈ I, p j) * (p k * ind k) + p k * ind k ^ 2 := by
          ring
      _ = _ := by rw [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
    hsumind]
  ring

section DerivBound

noncomputable local instance instNRmat : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma entry_le_norm (M : Matrix d d ℂ) (i j : d) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ‖M i j‖₊ ≤ ∑ k, ‖M i k‖₊ :=
    Finset.single_le_sum (f := fun k => ‖M i k‖₊) (fun k _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ k, ‖M i k‖₊ ≤ (Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊ :=
    Finset.le_sup (f := fun i => ∑ k, ‖M i k‖₊) (Finset.mem_univ i)
  have h3 := h1.trans h2
  exact_mod_cast h3

lemma norm_le_of_entries (M : Matrix d d ℂ) (K : ℝ) (hK : 0 ≤ K) (h : ∀ i j, ‖M i j‖ ≤ K) :
    ‖M‖ ≤ Fintype.card d * K := by
  rw [Matrix.linfty_opNorm_def]
  have hB : 0 ≤ (Fintype.card d : ℝ) * K := by positivity
  have hsup : ((Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊) ≤
      ((Fintype.card d : ℝ) * K).toNNReal := by
    apply Finset.sup_le
    intro i _
    rw [Real.le_toNNReal_iff_coe_le hB, NNReal.coe_sum]
    calc ∑ k, (‖M i k‖₊ : ℝ) = ∑ k, ‖M i k‖ := rfl
      _ ≤ ∑ _k : d, K := Finset.sum_le_sum fun k _ => h i k
      _ = Fintype.card d * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (((Finset.univ : Finset d).sup fun i => ∑ k, ‖M i k‖₊ : NNReal) : ℝ)
      ≤ (((Fintype.card d : ℝ) * K).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hsup
    _ = _ := Real.coe_toNNReal _ hB

lemma deriv_bound {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    ∃ K : ℝ, ∀ Y : Matrix d d ℂ, (∀ i j, ‖Y i j‖ ≤ (Fintype.card d : ℝ)) →
      ∀ i j, ‖(matDeriv (expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) Y) 0) i j‖ ≤ K := by
  obtain ⟨X, hX⟩ : ∃ X, X = cd U (fun i => -((Real.log (p i) : ℝ) : ℂ)) := ⟨_, rfl⟩
  rw [← hX]
  have hE0 : NormedSpace.exp (-X) = cd U (fun i => (p i : ℂ)) := by
    rw [hX, cd_neg, cd_exp hU]
    congr 1
    ext i
    rw [neg_neg, ← Complex.ofReal_exp, Real.exp_log (hp i)]
  have hT0 : Matrix.trace (NormedSpace.exp (-X)) = 1 := by
    rw [hE0, cd_trace hU]; exact_mod_cast hsum
  have hL0 := ((NormedSpace.exp_analytic (𝕂 := ℂ) (-X)).differentiableAt).hasFDerivAt
  have hL := hL0.restrictScalars ℝ
  let ent : d → d → (Matrix d d ℂ →L[ℝ] ℂ) := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  let tr : Matrix d d ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
  set c : ℝ := (Fintype.card d : ℝ) with hc
  obtain ⟨G, hG⟩ : ∃ G : d → d → Matrix d d ℂ,
      G = fun k l => fderiv ℂ NormedSpace.exp (-X) (Matrix.single k l 1) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∑ i, ∑ j, ∑ k, ∑ l, ‖G k l i j‖ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ i, ∑ j, ‖cd U (fun i => (p i : ℂ)) i j‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨c * (c * M) * R + c * M, ?_⟩
  intro Y hY i j
  -- derivative of the exponent path
  have hγ : HasDerivAt (fun θ : ℝ => -(X + (θ : ℂ) • Y)) (-((1 : ℂ) • Y)) 0 :=
    ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const Y |>.const_add X).neg
  have hγ0 : -(X + ((0 : ℝ) : ℂ) • Y) = -X := by simp
  have hL' : HasFDerivAt NormedSpace.exp ((fderiv ℂ NormedSpace.exp (-X)).restrictScalars ℝ)
      (-(X + ((0 : ℝ) : ℂ) • Y)) := by
    rw [hγ0]; exact hL
  set E' := ((fderiv ℂ NormedSpace.exp (-X)).restrictScalars ℝ) (-((1 : ℂ) • Y)) with hE'
  have hE : HasDerivAt (fun θ : ℝ => NormedSpace.exp (-(X + (θ : ℂ) • Y))) E' 0 :=
    hL'.comp_hasDerivAt (0 : ℝ) hγ
  have hT : HasDerivAt (fun θ : ℝ => Matrix.trace (NormedSpace.exp (-(X + (θ : ℂ) • Y))))
      (Matrix.trace E') 0 :=
    (tr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hE)
  have hEij : HasDerivAt (fun θ : ℝ => NormedSpace.exp (-(X + (θ : ℂ) • Y)) i j) (E' i j) 0 :=
    ((ent i j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hE)
  have hT0' : Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))) ≠ 0 := by
    rw [hγ0, hT0]; exact one_ne_zero
  have hg := (hT.fun_inv hT0').mul hEij
  have hfun : (fun θ : ℝ => expFam X Y θ i j) = fun θ : ℝ =>
      (Matrix.trace (NormedSpace.exp (-(X + (θ : ℂ) • Y))))⁻¹ *
        NormedSpace.exp (-(X + (θ : ℂ) • Y)) i j := by
    funext θ
    simp [expFam, gibbs, Matrix.smul_apply]
  have hderiv : (matDeriv (expFam X Y) 0) i j =
      -Matrix.trace E' / Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))) ^ 2 *
          NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y)) i j +
        (Matrix.trace (NormedSpace.exp (-(X + ((0 : ℝ) : ℂ) • Y))))⁻¹ * E' i j := by
    unfold matDeriv
    rw [Matrix.of_apply, hfun]
    exact hg.deriv
  rw [hderiv, hγ0, hT0, hE0]
  simp only [one_pow, div_one, inv_one, one_mul]
  -- expand E' in the matrix-unit basis
  have hYsum : -((1 : ℂ) • Y) = ∑ k, ∑ l, (-Y k l) • Matrix.single k l (1 : ℂ) := by
    rw [one_smul]
    conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    ext a b
    simp only [Matrix.neg_apply, Matrix.single_apply]
    split_ifs <;> simp
  have hE'ij : ∀ a b, E' a b = ∑ k, ∑ l, (-Y k l) * G k l a b := by
    intro a b
    rw [hE', ContinuousLinearMap.coe_restrictScalars', hYsum, map_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hG]
  have hE'b : ∀ a b, ‖E' a b‖ ≤ c * M := by
    intro a b
    rw [hE'ij]
    calc ‖∑ k, ∑ l, (-Y k l) * G k l a b‖ ≤ ∑ k, ∑ l, ‖(-Y k l) * G k l a b‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_sum_le _ _)
      _ ≤ ∑ k, ∑ l, c * ‖G k l a b‖ := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul, norm_neg]
          exact mul_le_mul_of_nonneg_right (hY k l) (norm_nonneg _)
      _ = c * ∑ k, ∑ l, ‖G k l a b‖ := by simp only [Finset.mul_sum]
      _ ≤ c * M := by
          apply mul_le_mul_of_nonneg_left _ hc0
          have h1 : ∑ k, ∑ l, ‖G k l a b‖ ≤ ∑ j, ∑ k, ∑ l, ‖G k l a j‖ :=
            Finset.single_le_sum (f := fun j => ∑ k, ∑ l, ‖G k l a j‖)
              (fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _)
              (Finset.mem_univ b)
          have h2 : ∑ j, ∑ k, ∑ l, ‖G k l a j‖ ≤ M := by
            rw [hM]
            exact Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ∑ l, ‖G k l i j‖)
              (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
                Finset.sum_nonneg fun l _ => norm_nonneg _) (Finset.mem_univ a)
          exact h1.trans h2
  have hTn : ‖Matrix.trace E'‖ ≤ c * (c * M) := by
    unfold Matrix.trace
    calc ‖∑ k, Matrix.diag E' k‖ ≤ ∑ k, ‖Matrix.diag E' k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : d, c * M := Finset.sum_le_sum fun k _ => hE'b k k
      _ = c * (c * M) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρij : ‖cd U (fun i => (p i : ℂ)) i j‖ ≤ R := by
    have h1 : ‖cd U (fun i => (p i : ℂ)) i j‖ ≤ ∑ b, ‖cd U (fun i => (p i : ℂ)) i b‖ :=
      Finset.single_le_sum (f := fun b => ‖cd U (fun i => (p i : ℂ)) i b‖)
        (fun b _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ b, ‖cd U (fun i => (p i : ℂ)) i b‖ ≤ R := by
      rw [hR]
      exact Finset.single_le_sum (f := fun a => ∑ b, ‖cd U (fun i => (p i : ℂ)) a b‖)
        (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _) (Finset.mem_univ i)
    exact h1.trans h2
  calc ‖-Matrix.trace E' * cd U (fun i => (p i : ℂ)) i j + E' i j‖
      ≤ ‖Matrix.trace E'‖ * ‖cd U (fun i => (p i : ℂ)) i j‖ + ‖E' i j‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_neg]
    _ ≤ c * (c * M) * R + c * M := by
        have h2 : 0 ≤ ‖cd U (fun i => (p i : ℂ)) i j‖ := norm_nonneg _
        have := hE'b i j
        nlinarith [norm_nonneg (Matrix.trace E')]

end DerivBound

lemma unitary_entry_le {V : Matrix d d ℂ} (hV : V ∈ unitaryGroup d ℂ) (a b : d) : ‖V a b‖ ≤ 1 := by
  have h := congrFun (congrFun (conj_mul_unitary hV) b) b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ x, ‖V x b‖ ^ 2 = 1 := by
    have := congrArg Complex.re h
    rw [Complex.re_sum] at this
    simp only [Complex.one_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h3 : ‖V a b‖ ^ 2 ≤ 1 := by
    rw [← h2]
    exact Finset.single_le_sum (f := fun x => ‖V x b‖ ^ 2) (fun x _ => sq_nonneg _)
      (Finset.mem_univ a)
  nlinarith [norm_nonneg (V a b)]

lemma rayleigh_bounds (V : Matrix d d ℂ) (hV : V ∈ unitaryGroup d ℂ) (μ : d → ℝ) (k0 k1 : d)
    (h0 : ∀ k, μ k0 ≤ μ k) (h1 : ∀ k, μ k ≤ μ k1) :
    IsLeast (rayleighSet (cd V (fun i => (μ i : ℂ)))) (μ k0) ∧
      IsGreatest (rayleighSet (cd V (fun i => (μ i : ℂ)))) (μ k1) := by
  refine ⟨⟨rayleigh_col V hV μ k0, ?_⟩, ⟨rayleigh_col V hV μ k1, ?_⟩⟩
  · rintro r ⟨v, hv, rfl⟩
    rw [rayleigh_cd]
    calc μ k0 = ∑ i, μ k0 * ‖(Vᴴ *ᵥ v) i‖ ^ 2 := by rw [← Finset.mul_sum, unit_sum V hV v hv, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h0 i) (sq_nonneg _)
  · rintro r ⟨v, hv, rfl⟩
    rw [rayleigh_cd]
    calc ∑ i, μ i * ‖(Vᴴ *ᵥ v) i‖ ^ 2 ≤ ∑ i, μ k1 * ‖(Vᴴ *ᵥ v) i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h1 i) (sq_nonneg _)
      _ = μ k1 := by rw [← Finset.mul_sum, unit_sum V hV v hv, mul_one]

lemma reduce_dir (X : Matrix d d ℂ) (hX : X.IsHermitian) (X' : Matrix d d ℂ) (hX' : X'.IsHermitian)
    (hsn : specSeminorm X' = 1) :
    ∃ Y : Matrix d d ℂ, (∀ i j, ‖Y i j‖ ≤ (Fintype.card d : ℝ)) ∧ expFam X X' = expFam X Y := by
  have hspec0 : X' = (hX'.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hX'.eigenvalues i : ℝ) : ℂ)) *
        (hX'.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hX'.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hV : (hX'.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hX'.eigenvectorUnitary.2
  obtain ⟨V, hVdef⟩ : ∃ V, V = (hX'.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = hX'.eigenvalues := ⟨_, rfl⟩
  rw [← hVdef, ← hμdef] at hspec0
  rw [← hVdef] at hV
  have hspec : X' = cd V (fun i => (μ i : ℂ)) := hspec0
  -- d is nonempty
  have hne : (Finset.univ : Finset d).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hemp : rayleighSet X' = ∅ := by
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, hv, -⟩
      have : star v ⬝ᵥ v = 0 := by
        simp [dotProduct, hcon]
      rw [this] at hv
      exact zero_ne_one hv
    unfold specSeminorm lamMax lamMin at hsn
    rw [hemp, Real.sSup_empty, Real.sInf_empty] at hsn
    norm_num at hsn
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ μ hne
  obtain ⟨k1, -, hk1⟩ := Finset.exists_max_image Finset.univ μ hne
  have hb := rayleigh_bounds V hV μ k0 k1 (fun k => hk0 k (Finset.mem_univ k))
    (fun k => hk1 k (Finset.mem_univ k))
  have hgap : μ k1 - μ k0 = 1 := by
    rw [hspec] at hsn
    unfold specSeminorm lamMax lamMin at hsn
    rw [hb.2.csSup_eq, hb.1.csInf_eq] at hsn
    exact hsn
  refine ⟨cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ)), ?_, ?_⟩
  · intro i j
    rw [cd_apply]
    calc ‖∑ k, V i k * ((μ k - μ k0 : ℝ) : ℂ) * star (V j k)‖
        ≤ ∑ k, ‖V i k * ((μ k - μ k0 : ℝ) : ℂ) * star (V j k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
          have e1 := unitary_entry_le hV i k
          have e2 := unitary_entry_le hV j k
          have e3 : |μ k - μ k0| ≤ 1 := by
            rw [abs_le]
            constructor
            · linarith [hk0 k (Finset.mem_univ k)]
            · linarith [hk1 k (Finset.mem_univ k)]
          have := norm_nonneg (V i k)
          have := norm_nonneg (V j k)
          have := abs_nonneg (μ k - μ k0)
          calc ‖V i k‖ * |μ k - μ k0| * ‖V j k‖ ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by ring
      _ = (Fintype.card d : ℝ) := by simp
  · funext θ
    unfold expFam
    have hX'Y : X' = cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ)) + ((μ k0 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      rw [hspec, ← cd_const hV, cd_add]
      congr 1
      ext i
      push_cast
      ring
    have hHerm : (X + (θ : ℂ) • cd V (fun i => ((μ i - μ k0 : ℝ) : ℂ))).IsHermitian := by
      apply hX.add
      rw [cd_smul]
      have : (fun i => (θ : ℂ) * ((μ i - μ k0 : ℝ) : ℂ)) = fun i => ((θ * (μ i - μ k0) : ℝ) : ℂ) := by
        ext i; push_cast; ring
      rw [this]
      exact cd_isHermitian V _
    have := (PlanckThermal.seminorm_props (d := d)).2.2.2 1 (θ * μ k0) _ hHerm
    rw [← this, hX'Y]
    congr 1
    rw [smul_add, smul_smul, add_assoc]
    congr 2
    push_cast
    ring

lemma sld_bound {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (K : ℝ) : ∃ C : ℝ, ∀ A : Matrix d d ℂ, (∀ i j, ‖A i j‖ ≤ K) →
      sldMetric (cd U (fun i => (p i : ℂ))) A ≤ C := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  set c : ℝ := (Fintype.card d : ℝ)
  refine ⟨∑ i, ∑ j, 2 * (K * (c * c)) ^ 2 / (hH.eigenvalues i + hH.eigenvalues j), ?_⟩
  intro A hA
  unfold sldMetric
  rw [dif_pos hH]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hne : hH.eigenvalues i + hH.eigenvalues j ≠ 0 := (add_pos (hlam i) (hlam j)).ne'
  have hpos : 0 < hH.eigenvalues i + hH.eigenvalues j := add_pos (hlam i) (hlam j)
  rw [if_neg hne]
  apply div_le_div_of_nonneg_right _ hpos.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    obtain ⟨a⟩ : Nonempty d := ⟨i⟩
    have := hA a a
    linarith [norm_nonneg (A a a)]
  have hent : ‖(((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ * A *
      (hH.eigenvectorUnitary : Matrix d d ℂ)) i j‖ ≤ K * (c * c) := by
    simp only [Matrix.mul_apply]
    calc ‖∑ l, (∑ k, ((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l) *
          (hH.eigenvectorUnitary : Matrix d d ℂ) l j‖
        ≤ ∑ l, ∑ k, ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ * ‖A k l‖ *
            ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
          rw [norm_mul]
          calc ‖∑ k, ((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l‖ *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖
              ≤ (∑ k, ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k * A k l‖) *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ :=
                mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
            _ = _ := by rw [Finset.sum_mul]; simp only [norm_mul]
      _ ≤ ∑ _l : d, ∑ _k : d, K := by
          refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun k _ => ?_
          have e1 : ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ ≤ 1 := by
            rw [Matrix.conjTranspose_apply, norm_star]; exact unitary_entry_le hW k i
          have e2 := unitary_entry_le hW l j
          have := norm_nonneg (((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k)
          have := norm_nonneg (A k l)
          calc ‖((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ i k‖ * ‖A k l‖ *
                ‖(hH.eigenvectorUnitary : Matrix d d ℂ) l j‖ ≤ 1 * K * 1 := by
                gcongr
                exact hA k l
            _ = K := by ring
      _ = K * (c * c) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h0 := norm_nonneg ((((hH.eigenvectorUnitary : Matrix d d ℂ))ᴴ * A *
      (hH.eigenvectorUnitary : Matrix d d ℂ)) i j)
  exact pow_le_pow_left₀ h0 hent 2

lemma chiSet_bdd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) :
    BddAbove {x : ℝ | ∃ X' : Matrix d d ℂ, X'.IsHermitian ∧ specSeminorm X' = 1 ∧
      x = Real.sqrt (qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ))))) X') 0)} := by
  rw [cfc_cd hU p Real.log, cd_neg]
  obtain ⟨K, hK⟩ := deriv_bound hU p hp hsum
  obtain ⟨C, hC⟩ := sld_bound hU p hp K
  refine ⟨Real.sqrt C, ?_⟩
  rintro x ⟨X', hX', hsn, rfl⟩
  have hXH : (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))).IsHermitian := by
    have : (fun i => -((Real.log (p i) : ℝ) : ℂ)) = fun i => ((-Real.log (p i) : ℝ) : ℂ) := by
      ext i; push_cast; ring
    rw [this]; exact cd_isHermitian U _
  obtain ⟨Y, hYb, hYeq⟩ := reduce_dir _ hXH X' hX' hsn
  unfold qfi
  rw [hYeq]
  have h0 : expFam (cd U (fun i => -((Real.log (p i) : ℝ) : ℂ))) Y 0 = cd U (fun i => (p i : ℂ)) := by
    unfold expFam
    rw [Complex.ofReal_zero, zero_smul, add_zero]
    have : (fun i => -((Real.log (p i) : ℝ) : ℂ)) = fun i => ((-Real.log (p i) : ℝ) : ℂ) := by
      ext i; push_cast; ring
    rw [this, gibbs_cd hU]
    congr 1
    ext i
    have h2 : ∀ j, Real.exp (-1 * -Real.log (p j)) = p j := by
      intro j; rw [show -1 * -Real.log (p j) = Real.log (p j) by ring, Real.exp_log (hp j)]
    simp only [h2, hsum, div_one]
  rw [h0]
  exact Real.sqrt_le_sqrt (hC _ (hK Y hYb))

/-- The diagonal bound `√(P(1−P)) ≤ χ̃(ρ)` for a full-rank `ρ = U diag(p) U†` and any coarse
graining `I`. -/
lemma chi_lower {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (I : Finset d) :
    Real.sqrt ((∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i)) ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) := by
  unfold chiTildeRho
  by_cases hI : I.Nonempty ∧ Iᶜ.Nonempty
  · obtain ⟨hI₁, hI₀⟩ := hI
    apply le_csSup (chiSet_bdd hU p hp hsum)
    refine ⟨cd U (fun i => ((if i ∈ I then 1 else 0 : ℝ) : ℂ)), cd_isHermitian U _, ?_, ?_⟩
    · rw [seminorm_ind U hU I hI₁ hI₀ 1, abs_one]
    · rw [qfi_ind hU p hp hsum I]
  · -- P (1 - P) = 0
    have hP : (∑ i ∈ I, p i) * (1 - ∑ i ∈ I, p i) = 0 := by
      rcases not_and_or.mp hI with h | h
      · rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.sum_empty, zero_mul]
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at h
        rw [h, hsum, sub_self, mul_zero]
    rw [hP, Real.sqrt_zero]
    apply Real.sSup_nonneg
    rintro x ⟨X', -, -, rfl⟩
    exact Real.sqrt_nonneg _

section PairDeriv

noncomputable local instance instNRmat2 : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat2 : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

/-- The symmetric pair of matrix units `|a⟩⟨b| + |b⟩⟨a|`. -/
def pm (a b : d) : Matrix d d ℂ := Matrix.single a b 1 + Matrix.single b a 1

lemma pm_apply (a b i j : d) :
    pm a b i j = (if a = i ∧ b = j then 1 else 0) + (if b = i ∧ a = j then 1 else 0) := by
  simp [pm, Matrix.single_apply]

/-- The divided difference of `exp`. -/
noncomputable def gdd (x y : ℝ) : ℝ :=
  if x = y then Real.exp x else (Real.exp x - Real.exp y) / (x - y)

lemma hasDerivAt_path (A C : Matrix d d ℂ) :
    HasDerivAt (fun θ : ℝ => A + (θ : ℂ) • C) C 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const C).const_add A
  exact h.congr_deriv (by simp)

lemma hasDerivAt_exp_path (A C : Matrix d d ℂ) :
    HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C))
      (fderiv ℂ NormedSpace.exp A C) 0 := by
  have hL0 := ((NormedSpace.exp_analytic (𝕂 := ℂ) A).differentiableAt).hasFDerivAt
  have hL := hL0.restrictScalars ℝ
  have hγ := hasDerivAt_path A C
  have hγ0 : A + ((0 : ℝ) : ℂ) • C = A := by simp
  have hL' : HasFDerivAt NormedSpace.exp ((fderiv ℂ NormedSpace.exp A).restrictScalars ℝ)
      (A + ((0 : ℝ) : ℂ) • C) := by
    rw [hγ0]; exact hL
  exact hL'.comp_hasDerivAt (0 : ℝ) hγ

lemma conjU_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (X Y : Matrix d d ℂ) :
    Uᴴ * (X * Y) * U = (Uᴴ * X * U) * (Uᴴ * Y * U) := by
  have hUU' : U * Uᴴ = 1 := unitary_mul_conj hU
  calc Uᴴ * (X * Y) * U = Uᴴ * X * (U * Uᴴ) * Y * U := by
        rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma conjU_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    Uᴴ * cd U f * U = diagonal f := by
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  unfold cd
  calc Uᴴ * (U * diagonal f * Uᴴ) * U = (Uᴴ * U) * diagonal f * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

lemma conjU_pm {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    Uᴴ * (U * M * Uᴴ) * U = M := by
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]

lemma fderiv_exp_pair {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (α : d → ℝ) (a b : d)
    (hab : a ≠ b) :
    fderiv ℂ NormedSpace.exp (cd U (fun i => (α i : ℂ))) (U * pm a b * Uᴴ) =
      U * (((gdd (α a) (α b) : ℝ) : ℂ) • pm a b) * Uᴴ := by
  obtain ⟨A, hA⟩ : ∃ A, A = cd U (fun i => (α i : ℂ)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = U * pm a b * Uᴴ := ⟨_, rfl⟩
  rw [← hA, ← hC]
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℂ NormedSpace.exp A C := ⟨_, rfl⟩
  rw [← hD]
  have hF : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D 0 := by
    rw [hD]; exact hasDerivAt_exp_path A C
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  have hUU' : U * Uᴴ = 1 := unitary_mul_conj hU
  have hE0 : NormedSpace.exp A = cd U (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hA, cd_exp hU]
    congr 1
    ext i
    rw [Complex.ofReal_exp]
  suffices hs : Uᴴ * D * U = ((gdd (α a) (α b) : ℝ) : ℂ) • pm a b by
    calc D = U * (Uᴴ * D * U) * Uᴴ := by
          calc D = (U * Uᴴ) * D * (U * Uᴴ) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs]
  have hCd : Uᴴ * C * U = pm a b := by rw [hC]; exact conjU_pm hU _
  have hAd : Uᴴ * A * U = diagonal (fun i => (α i : ℂ)) := by rw [hA]; exact conjU_cd hU _
  have hEd : Uᴴ * NormedSpace.exp A * U = diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hE0]; exact conjU_cd hU _
  by_cases heq : α a = α b
  · -- commuting case
    have hdiag_comm : diagonal (fun i => (α i : ℂ)) * pm a b = pm a b * diagonal (fun i => (α i : ℂ)) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, pm_apply]
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        have h2 : ¬ (b = a ∧ a = b) := fun h => hab h.2
        simp [h2, heq]
      · by_cases h2 : b = i ∧ a = j
        · obtain ⟨rfl, rfl⟩ := h2
          simp [h1, heq]
        · simp [h1, h2]
    have hcomm : Commute A C := by
      show A * C = C * A
      have e1 : A * C = U * (diagonal (fun i => (α i : ℂ)) * pm a b) * Uᴴ := by
        rw [hA, hC]; unfold cd
        calc U * diagonal (fun i => (α i : ℂ)) * Uᴴ * (U * pm a b * Uᴴ)
            = U * diagonal (fun i => (α i : ℂ)) * (Uᴴ * U) * pm a b * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      have e2 : C * A = U * (pm a b * diagonal (fun i => (α i : ℂ))) * Uᴴ := by
        rw [hA, hC]; unfold cd
        calc U * pm a b * Uᴴ * (U * diagonal (fun i => (α i : ℂ)) * Uᴴ)
            = U * pm a b * (Uᴴ * U) * diagonal (fun i => (α i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [e1, e2, hdiag_comm]
    have hF2 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C))
        (NormedSpace.exp A * C) 0 := by
      have h1 : (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) =
          fun θ : ℝ => NormedSpace.exp A * NormedSpace.exp ((θ : ℂ) • C) := by
        funext θ
        exact Matrix.exp_add_of_commute _ _ (hcomm.smul_right _)
      rw [h1]
      have h0 := hasDerivAt_exp_path (0 : Matrix d d ℂ) C
      have hz : fderiv ℂ NormedSpace.exp (0 : Matrix d d ℂ) = 1 :=
        (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix d d ℂ)).fderiv
      rw [hz] at h0
      have h3 := h0.const_mul (NormedSpace.exp A)
      simp only [zero_add] at h3
      exact h3
    have hDeq : D = NormedSpace.exp A * C := hF.unique hF2
    rw [hDeq, conjU_mul hU, hEd, hCd]
    ext i j
    rw [Matrix.diagonal_mul, pm_apply, Matrix.smul_apply, pm_apply]
    unfold gdd
    rw [if_pos heq]
    by_cases h1 : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h1
      simp
    · by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        simp [h1, heq]
      · simp [h1, h2]
  · -- non-commuting case
    -- (i) the commutation identity
    have hγ := hasDerivAt_path A C
    have hcomθ : (fun θ : ℝ => (A + (θ : ℂ) • C) * NormedSpace.exp (A + (θ : ℂ) • C)) =
        fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C) * (A + (θ : ℂ) • C) := by
      funext θ
      exact ((Commute.refl (A + (θ : ℂ) • C)).exp_right).eq
    have hl := hγ.fun_mul hF
    have hr := hF.fun_mul hγ
    rw [hcomθ] at hl
    have hid := hl.unique hr
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hid
    -- hid : C * exp A + A * D = D * A + exp A * C
    have hid' : pm a b * diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) +
        diagonal (fun i => (α i : ℂ)) * (Uᴴ * D * U) =
        (Uᴴ * D * U) * diagonal (fun i => (α i : ℂ)) +
          diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) * pm a b := by
      have := congrArg (fun M => Uᴴ * M * U) hid
      simp only [Matrix.mul_add, Matrix.add_mul] at this
      rw [conjU_mul hU, conjU_mul hU, conjU_mul hU, conjU_mul hU, hCd, hAd, hEd] at this
      exact this
    -- (ii) sign flips
    have hflip : ∀ c : d, (Uᴴ * D * U) = -(diagonal (fun i => if i = c then (-1 : ℂ) else 1) *
        (Uᴴ * D * U) * diagonal (fun i => if i = c then (-1 : ℂ) else 1)) ∨ ¬ (c = a ∨ c = b) := by
      intro c
      by_cases hc : c = a ∨ c = b
      · left
        set S : Matrix d d ℂ := cd U (fun i => if i = c then (-1 : ℂ) else 1) with hS
        have hSS : S * S = 1 := by
          rw [hS, cd_mul hU]
          rw [show (fun i => (if i = c then (-1 : ℂ) else 1) * (if i = c then (-1 : ℂ) else 1)) =
            fun _ => (1 : ℂ) by ext i; split_ifs <;> norm_num]
          rw [cd_const hU, one_smul]
        have hSinv : S⁻¹ = S := Matrix.inv_eq_right_inv hSS
        have hSunit : IsUnit S := ⟨⟨S, S, hSS, hSS⟩, rfl⟩
        have hSA : S * A * S = A := by
          rw [hS, hA, cd_mul hU, cd_mul hU]
          congr 1
          ext i
          split_ifs <;> ring
        have hSC : S * C * S = -C := by
          have : Uᴴ * (S * C * S) * U = -(pm a b) := by
            rw [conjU_mul hU, conjU_mul hU, hCd, hS, conjU_cd hU]
            ext i j
            rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, pm_apply]
            rcases hc with rfl | rfl
            · by_cases h1 : c = i ∧ b = j
              · obtain ⟨rfl, rfl⟩ := h1
                simp [hab, Ne.symm hab]
              · by_cases h2 : b = i ∧ c = j
                · obtain ⟨rfl, rfl⟩ := h2
                  simp [hab, Ne.symm hab]
                · simp [h1, h2]
            · by_cases h1 : a = i ∧ c = j
              · obtain ⟨rfl, rfl⟩ := h1
                simp [hab, Ne.symm hab]
              · by_cases h2 : c = i ∧ a = j
                · obtain ⟨rfl, rfl⟩ := h2
                  simp [hab, Ne.symm hab]
                · simp [h1, h2]
          calc S * C * S = U * (Uᴴ * (S * C * S) * U) * Uᴴ := by
                calc S * C * S = (U * Uᴴ) * (S * C * S) * (U * Uᴴ) := by
                      rw [hUU', Matrix.one_mul, Matrix.mul_one]
                  _ = _ := by simp only [Matrix.mul_assoc]
            _ = -C := by
                rw [this, hC, Matrix.mul_neg, Matrix.neg_mul]
        have hfun : (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) =
            fun θ : ℝ => S * NormedSpace.exp (A + (θ : ℂ) • C) * S := by
          funext θ
          have h1 : A + ((-θ : ℝ) : ℂ) • C = S * (A + (θ : ℂ) • C) * S⁻¹ := by
            rw [hSinv, Matrix.mul_add, Matrix.add_mul, hSA, Matrix.mul_smul, Matrix.smul_mul, hSC]
            push_cast
            rw [neg_smul, smul_neg]
          rw [h1, Matrix.exp_conj S _ hSunit, hSinv]
        have hneg : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) (-D) 0 := by
          have h0 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D (-(0 : ℝ)) := by
            rw [neg_zero]; exact hF
          refine (h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
          simp
        have hconj := (hF.const_mul S).mul_const S
        rw [hfun] at hneg
        have hDS := hneg.unique hconj
        -- -D = S * D * S
        have := congrArg (fun M => Uᴴ * M * U) hDS
        rw [conjU_mul hU, conjU_mul hU, hS, conjU_cd hU] at this
        rw [Matrix.mul_neg, Matrix.neg_mul] at this
        rw [← this, neg_neg]
      · right; exact hc
    ext i j
    rw [Matrix.smul_apply, pm_apply, smul_eq_mul]
    have hid_ij := congrFun (congrFun hid' i) j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, pm_apply] at hid_ij
    unfold gdd
    rw [if_neg heq]
    have hne' : (α a : ℂ) - (α b : ℂ) ≠ 0 := by
      intro h; apply heq; exact_mod_cast sub_eq_zero.mp h
    by_cases h1 : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h1
      have h2 : ¬ (b = a ∧ a = b) := fun h => hab h.2
      simp only [and_self, if_true, h2, if_false, add_zero, mul_one] at hid_ij ⊢
      push_cast at hid_ij ⊢
      field_simp
      linear_combination hid_ij
    · by_cases h2 : b = i ∧ a = j
      · obtain ⟨rfl, rfl⟩ := h2
        simp only [h1, and_self, if_true, if_false, zero_add, mul_one] at hid_ij ⊢
        have hne'' : (α b : ℂ) - (α a : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast (sub_eq_zero.mp h).symm
        push_cast at hid_ij ⊢
        field_simp
        linear_combination -hid_ij
      · simp only [h1, h2, if_false, add_zero, mul_zero]
        -- off-pair entries vanish by a sign flip
        by_cases hib : i ≠ b ∧ j ≠ b
        · rcases hflip b with hf | hf
          · have := congrFun (congrFun hf i) j
            simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
              if_neg hib.1, if_neg hib.2, one_mul, mul_one] at this
            linear_combination this / 2
          · exact absurd (Or.inr rfl) hf
        · have hia : i ≠ a ∧ j ≠ a := by
            push Not at hib
            constructor
            · intro hia
              subst hia
              by_cases hjb : j = b
              · exact h1 ⟨rfl, hjb.symm⟩
              · have := hib (fun h => hab h)
                exact hjb this
            · intro hja
              subst hja
              by_cases hib' : i = b
              · exact h2 ⟨hib'.symm, rfl⟩
              · exact hab ((hib hib').symm ▸ rfl)
          rcases hflip a with hf | hf
          · have := congrFun (congrFun hf i) j
            simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
              if_neg hia.1, if_neg hia.2, one_mul, mul_one] at this
            linear_combination this / 2
          · exact absurd (Or.inl rfl) hf

end PairDeriv

lemma conj_both {W : Matrix d d ℂ} (hW : W ∈ unitaryGroup d ℂ) (Z : Matrix d d ℂ) :
    W * (Wᴴ * Z * W) * Wᴴ = Z := by
  have h1 : W * Wᴴ = 1 := unitary_mul_conj hW
  calc W * (Wᴴ * Z * W) * Wᴴ = (W * Wᴴ) * Z * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = Z := by rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Basis independence of the SLD metric of a full-rank state `ρ = U diag(p) U†`. -/
lemma sld_basis {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (M : Matrix d d ℂ) :
    sldMetric (cd U (fun i => (p i : ℂ))) (U * M * Uᴴ) =
      ∑ k, ∑ l, 2 * ‖M k l‖ ^ 2 / (p k + p l) := by
  have hH : (cd U (fun i => (p i : ℂ))).IsHermitian := cd_isHermitian U p
  have hPD := cd_posDef hU p hp
  unfold sldMetric
  rw [dif_pos hH]
  have hW : (hH.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hH.eigenvectorUnitary.2
  have hspec : cd U (fun i => (p i : ℂ)) = (hH.eigenvectorUnitary : Matrix d d ℂ) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
        (hH.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hlam : ∀ i, 0 < hH.eigenvalues i := fun i => hPD.eigenvalues_pos i
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hH.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hWdef, ← hlamdef]
  rw [← hWdef, ← hlamdef] at hspec
  rw [← hWdef] at hW
  rw [← hlamdef] at hlam
  have hWW : Wᴴ * W = 1 := conj_mul_unitary hW
  have hWW' : W * Wᴴ = 1 := unitary_mul_conj hW
  set ρ := cd U (fun i => (p i : ℂ)) with hρ
  set Aop := U * M * Uᴴ with hAop
  set B := Wᴴ * Aop * W with hB
  have hden : ∀ i j, (lam i : ℂ) + lam j ≠ 0 := by
    intro i j h
    have : lam i + lam j = 0 := by exact_mod_cast h
    linarith [hlam i, hlam j]
  have hdenp : ∀ k l, (p k : ℂ) + p l ≠ 0 := by
    intro k l h
    have : p k + p l = 0 := by exact_mod_cast h
    linarith [hp k, hp l]
  have hsum1 : (∑ i, ∑ j, (if lam i + lam j = 0 then (0 : ℝ) else
      2 * ‖B i j‖ ^ 2 / (lam i + lam j))) = ∑ i, ∑ j, 2 * ‖B i j‖ ^ 2 / (lam i + lam j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg (by linarith [hlam i, hlam j])]
  rw [hsum1]
  let Y' : Matrix d d ℂ := Matrix.of fun i j => 2 * B i j / ((lam i : ℂ) + lam j)
  let Yt : Matrix d d ℂ := Matrix.of fun k l => 2 * M k l / ((p k : ℂ) + p l)
  have hY1 : ρ * (U * Yt * Uᴴ) + (U * Yt * Uᴴ) * ρ = (2 : ℂ) • Aop := by
    have e : ρ * (U * Yt * Uᴴ) + (U * Yt * Uᴴ) * ρ =
        U * (diagonal (fun i => (p i : ℂ)) * Yt + Yt * diagonal (fun i => (p i : ℂ))) * Uᴴ := by
      rw [hρ]; unfold cd
      have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
      simp only [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc U * diagonal (fun i => (p i : ℂ)) * Uᴴ * (U * Yt * Uᴴ)
            = U * diagonal (fun i => (p i : ℂ)) * (Uᴴ * U) * Yt * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      · calc U * Yt * Uᴴ * (U * diagonal (fun i => (p i : ℂ)) * Uᴴ)
            = U * Yt * (Uᴴ * U) * diagonal (fun i => (p i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e, hAop]
    have e2 : diagonal (fun i => (p i : ℂ)) * Yt + Yt * diagonal (fun i => (p i : ℂ)) =
        (2 : ℂ) • M := by
      ext k l
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, Yt, Matrix.of_apply]
      field_simp [hdenp k l]
    rw [e2, Matrix.mul_smul, Matrix.smul_mul]
  have hY2 : ρ * (W * Y' * Wᴴ) + (W * Y' * Wᴴ) * ρ = (2 : ℂ) • Aop := by
    have e : ρ * (W * Y' * Wᴴ) + (W * Y' * Wᴴ) * ρ =
        W * (diagonal (fun i => ((lam i : ℝ) : ℂ)) * Y' + Y' * diagonal (fun i => ((lam i : ℝ) : ℂ))) * Wᴴ := by
      rw [hspec]
      simp only [Matrix.mul_add, Matrix.add_mul]
      congr 1
      · calc W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ * (W * Y' * Wᴴ)
            = W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Wᴴ * W) * Y' * Wᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      · calc W * Y' * Wᴴ * (W * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ)
            = W * Y' * (Wᴴ * W) * diagonal (fun i => ((lam i : ℝ) : ℂ)) * Wᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e]
    have e2 : diagonal (fun i => ((lam i : ℝ) : ℂ)) * Y' + Y' * diagonal (fun i => ((lam i : ℝ) : ℂ)) =
        (2 : ℂ) • B := by
      ext i j
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
        smul_eq_mul, Y', Matrix.of_apply]
      field_simp [hden i j]
    rw [e2, Matrix.mul_smul, Matrix.smul_mul, hB, conj_both hW]
  -- uniqueness of the Lyapunov solution
  have huniq : U * Yt * Uᴴ = W * Y' * Wᴴ := by
    set Z := U * Yt * Uᴴ - W * Y' * Wᴴ with hZ
    have hZ0 : ρ * Z + Z * ρ = 0 := by
      rw [hZ, Matrix.mul_sub, Matrix.sub_mul]
      have := hY1.trans hY2.symm
      rw [← sub_eq_zero] at this
      rw [← this]
      abel
    have hZ' : Wᴴ * Z * W = 0 := by
      have h1 : diagonal (fun i => ((lam i : ℝ) : ℂ)) * (Wᴴ * Z * W) +
          (Wᴴ * Z * W) * diagonal (fun i => ((lam i : ℝ) : ℂ)) = 0 := by
        have := congrArg (fun X => Wᴴ * X * W) hZ0
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
        rw [conjU_mul hW, conjU_mul hW, hspec, conjU_pm hW] at this
        exact this
      ext i j
      have := congrFun (congrFun h1 i) j
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
        at this
      rw [Matrix.zero_apply]
      have h2 : ((lam i : ℂ) + lam j) * (Wᴴ * Z * W) i j = 0 := by linear_combination this
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 (hden i j)
      · exact h3
    have : Z = 0 := by
      rw [← conj_both hW Z, hZ', Matrix.mul_zero, Matrix.zero_mul]
    exact sub_eq_zero.mp this
  -- evaluate both traces
  have htr1 : (Matrix.trace (Bᴴ * Y')).re = ∑ i, ∑ j, 2 * ‖B i j‖ ^ 2 / (lam i + lam j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Y',
      Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : star (B i j) * (2 * B i j / ((lam i : ℂ) + lam j)) =
        ((2 * ‖B i j‖ ^ 2 / (lam i + lam j) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_div_assoc', mul_left_comm, Complex.conj_mul']
      push_cast
      ring
    rw [h1, Complex.ofReal_re]
  have htr2 : (Matrix.trace (Mᴴ * Yt)).re = ∑ k, ∑ l, 2 * ‖M k l‖ ^ 2 / (p k + p l) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Yt,
      Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have h1 : star (M k l) * (2 * M k l / ((p k : ℂ) + p l)) =
        ((2 * ‖M k l‖ ^ 2 / (p k + p l) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_div_assoc', mul_left_comm, Complex.conj_mul']
      push_cast
      ring
    rw [h1, Complex.ofReal_re]
  have hlink1 : Matrix.trace (Bᴴ * Y') = Matrix.trace (Aopᴴ * (W * Y' * Wᴴ)) := by
    have e1 : Bᴴ * Y' = Wᴴ * (Aopᴴ * (W * Y')) := by
      rw [hB, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
  have hlink2 : Matrix.trace (Aopᴴ * (U * Yt * Uᴴ)) = Matrix.trace (Mᴴ * Yt) := by
    have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
    have e1 : Aopᴴ * (U * Yt * Uᴴ) = U * (Mᴴ * Yt) * Uᴴ := by
      rw [hAop, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc U * (Mᴴ * Uᴴ) * (U * Yt * Uᴴ) = U * Mᴴ * (Uᴴ * U) * Yt * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Mᴴ * Yt) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
  rw [← htr1, hlink1, ← huniq, hlink2, htr2]

lemma pm_conjTranspose (a b : d) : (pm a b)ᴴ = pm a b := by
  rw [pm, Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    star_one, add_comm]

lemma pm_trace (a b : d) (hab : a ≠ b) : Matrix.trace (pm a b) = 0 := by
  simp only [Matrix.trace, Matrix.diag, pm_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h1 : ¬ (a = i ∧ b = i) := fun h => hab (h.1.trans h.2.symm)
  have h2 : ¬ (b = i ∧ a = i) := fun h => hab (h.2.trans h.1.symm)
  simp [h1, h2]

lemma pm_mulVec (a b : d) (w : d → ℂ) :
    pm a b *ᵥ w = w b • Pi.single a (1 : ℂ) + w a • Pi.single b (1 : ℂ) := by
  rw [pm, Matrix.add_mulVec, Matrix.single_mulVec_eq, Matrix.single_mulVec_eq, one_mul, one_mul]

lemma pm_quad (a b : d) (w : d → ℂ) :
    star w ⬝ᵥ (pm a b *ᵥ w) = star (w a) * w b + star (w b) * w a := by
  rw [pm_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_single,
    dotProduct_single, smul_eq_mul, smul_eq_mul, Pi.star_apply, Pi.star_apply]
  ring

/-- The real entries of a pair matrix. -/
noncomputable def pq (a b k l : d) : ℝ :=
  (if a = k ∧ b = l then 1 else 0) + (if b = k ∧ a = l then 1 else 0)

lemma pm_apply_real (a b k l : d) : pm a b k l = ((pq a b k l : ℝ) : ℂ) := by
  rw [pm_apply, pq]
  split_ifs <;> simp

lemma pq_ne_zero_mem (a b k l : d) (h : pq a b k l ≠ 0) : k ∈ ({a, b} : Finset d) := by
  unfold pq at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : a = k ∧ b = l
  · exact Or.inl h1.1.symm
  · by_cases h2 : b = k ∧ a = l
    · exact Or.inr h2.1.symm
    · simp [h1, h2] at h

lemma pq_mul_eq_zero (P : Finset (d × d))
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2})
    (x y : d × d) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (k l : d) :
    pq x.1 x.2 k l * pq y.1 y.2 k l = 0 := by
  by_contra hne0
  have hx0 : pq x.1 x.2 k l ≠ 0 := left_ne_zero_of_mul hne0
  have hy0 : pq y.1 y.2 k l ≠ 0 := right_ne_zero_of_mul hne0
  exact Finset.disjoint_left.mp (hdisj x hx y hy hxy) (pq_ne_zero_mem _ _ _ _ hx0)
    (pq_ne_zero_mem _ _ _ _ hy0)

lemma pq_sq (a b k l : d) (hab : a ≠ b) : pq a b k l ^ 2 = pq a b k l := by
  unfold pq
  by_cases h1 : a = k ∧ b = l
  · have h2 : ¬ (b = k ∧ a = l) := fun h => hab (h1.1.trans h.1.symm)
    rw [if_pos h1, if_neg h2]; norm_num
  · rw [if_neg h1]
    by_cases h2 : b = k ∧ a = l
    · rw [if_pos h2]; norm_num
    · rw [if_neg h2]; norm_num

lemma sq_sum_of_mul_zero {ι : Type} (s : Finset ι) (t : ι → ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → t x * t y = 0) : (∑ x ∈ s, t x) ^ 2 = ∑ x ∈ s, t x ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_eq_single x]
  · ring
  · intro y hy hyx; exact h x hx y hy (Ne.symm hyx)
  · intro hcon; exact absurd hx hcon

lemma pair_sum_le (P : Finset (d × d)) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2})
    (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ x ∈ P, (f x.1 + f x.2) ≤ ∑ i, f i := by
  have hpd : (P : Set (d × d)).PairwiseDisjoint (fun x => ({x.1, x.2} : Finset d)) := by
    intro x hx y hy hxy
    exact hdisj x hx y hy hxy
  have h1 : ∑ x ∈ P, (f x.1 + f x.2) = ∑ i ∈ P.biUnion (fun x => ({x.1, x.2} : Finset d)), f i := by
    rw [Finset.sum_biUnion hpd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_pair (hne x hx)]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hf i)

lemma seminorm_pairs {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (P : Finset (d × d))
    (hP : P.Nonempty) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2}) :
    specSeminorm (((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ) = 1 := by
  set X' := ((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ with hX'
  have hray : ∀ v : d → ℂ, (star v ⬝ᵥ (X' *ᵥ v)).re =
      ∑ x ∈ P, ((star ((Uᴴ *ᵥ v) x.1)) * (Uᴴ *ᵥ v) x.2).re := by
    intro v
    have hsv : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
      rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
    have h1 : star v ⬝ᵥ (X' *ᵥ v) = ((1 / 2 : ℝ) : ℂ) *
        ∑ x ∈ P, star (Uᴴ *ᵥ v) ⬝ᵥ (pm x.1 x.2 *ᵥ (Uᴴ *ᵥ v)) := by
      rw [hX', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hsv]
    rw [h1]
    simp only [pm_quad]
    rw [Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (star ((Uᴴ *ᵥ v) x.2) * (Uᴴ *ᵥ v) x.1).re =
        (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re := by
      rw [show star ((Uᴴ *ᵥ v) x.2) * (Uᴴ *ᵥ v) x.1 =
        star (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2) by simp [mul_comm]]
      rw [Complex.star_def, Complex.conj_re]
    rw [Complex.add_re, this]
    ring
  obtain ⟨x₀, hx₀⟩ := hP
  have hab₀ := hne x₀ hx₀
  have hc2 : star ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  have htest : ∀ σ : ℂ, star σ * σ = 1 → σ.re / 2 ∈ rayleighSet X' := by
    intro σ hσ
    set c : ℂ := ((Real.sqrt (1 / 2) : ℝ) : ℂ) with hcdef
    set w : d → ℂ := Pi.single x₀.1 c + Pi.single x₀.2 (c * σ) with hw
    have hwa : w x₀.1 = c := by simp [hw, Pi.single_apply, Ne.symm hab₀]
    have hwb : w x₀.2 = c * σ := by simp [hw, Pi.single_apply, hab₀]
    have hw0 : ∀ i, i ≠ x₀.1 → i ≠ x₀.2 → w i = 0 := by
      intro i h1 h2; simp [hw, Pi.single_apply, h1, h2]
    have hUw : Uᴴ *ᵥ (U *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
    refine ⟨U *ᵥ w, ?_, ?_⟩
    · rw [Matrix.dotProduct_mulVec]
      have h : star (U *ᵥ w) ᵥ* U = star w := by
        rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
      rw [h]
      unfold dotProduct
      rw [Finset.sum_eq_add x₀.1 x₀.2 hab₀
        (fun i _ hi => by simp only [Pi.star_apply, hw0 i hi.1 hi.2, star_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Pi.star_apply, hwa, hwb, star_mul']
      calc star c * c + star c * star σ * (c * σ) = (star c * c) * (1 + star σ * σ) := by ring
        _ = 1 := by rw [hc2, hσ]; push_cast; norm_num
    · rw [hray, hUw]
      rw [Finset.sum_eq_single x₀]
      · rw [hwa, hwb, ← mul_assoc, hc2, Complex.re_ofReal_mul]
        ring
      · intro x hx hxx₀
        have hd := hdisj x hx x₀ hx₀ hxx₀
        have h1 : x.1 ∉ ({x₀.1, x₀.2} : Finset d) := fun h =>
          Finset.disjoint_left.mp hd (by simp) h
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1
        rw [hw0 x.1 h1.1 h1.2]
        simp
      · intro h; exact absurd hx₀ h
  have hup : 1 / 2 ∈ upperBounds (rayleighSet X') := by
    rintro r ⟨v, hv, rfl⟩
    rw [hray]
    have hsum := unit_sum U hU v hv
    have hb := pair_sum_le P hne hdisj (fun i => ‖(Uᴴ *ᵥ v) i‖ ^ 2) (fun i => sq_nonneg _)
    calc ∑ x ∈ P, (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re
        ≤ ∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h1 := Complex.re_le_norm (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2)
          rw [norm_mul, norm_star] at h1
          nlinarith [sq_nonneg (‖(Uᴴ *ᵥ v) x.1‖ - ‖(Uᴴ *ᵥ v) x.2‖)]
      _ = (∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2)) / 2 := by
          rw [Finset.sum_div]
      _ ≤ 1 / 2 := by rw [← hsum]; linarith
  have hlow : -(1 / 2) ∈ lowerBounds (rayleighSet X') := by
    rintro r ⟨v, hv, rfl⟩
    rw [hray]
    have hsum := unit_sum U hU v hv
    have hb := pair_sum_le P hne hdisj (fun i => ‖(Uᴴ *ᵥ v) i‖ ^ 2) (fun i => sq_nonneg _)
    have : -(∑ x ∈ P, (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re) ≤ 1 / 2 := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ x ∈ P, -(star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re
          ≤ ∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2) / 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h1 := Complex.abs_re_le_norm (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2)
            rw [norm_mul, norm_star] at h1
            have h2 := neg_abs_le (star ((Uᴴ *ᵥ v) x.1) * (Uᴴ *ᵥ v) x.2).re
            nlinarith [sq_nonneg (‖(Uᴴ *ᵥ v) x.1‖ - ‖(Uᴴ *ᵥ v) x.2‖)]
        _ = (∑ x ∈ P, (‖(Uᴴ *ᵥ v) x.1‖ ^ 2 + ‖(Uᴴ *ᵥ v) x.2‖ ^ 2)) / 2 := by
            rw [Finset.sum_div]
        _ ≤ 1 / 2 := by rw [← hsum]; linarith
    linarith
  have hmax : IsGreatest (rayleighSet X') (1 / 2) := by
    refine ⟨?_, hup⟩
    have := htest 1 (by simp)
    simpa using this
  have hmin : IsLeast (rayleighSet X') (-(1 / 2)) := by
    refine ⟨?_, hlow⟩
    have := htest (-1) (by simp)
    have e : ((-1 : ℂ).re / 2) = -(1 / 2) := by simp; ring
    rw [e] at this
    exact this
  unfold specSeminorm lamMax lamMin
  rw [hmax.csSup_eq, hmin.csInf_eq]
  ring

section PairQFI

noncomputable local instance instNRmat3 : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat3 : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma gdd_log (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    gdd (Real.log x) (Real.log y) = if x = y then x else (x - y) / (Real.log x - Real.log y) := by
  unfold gdd
  by_cases h : x = y
  · subst h; simp [Real.exp_log hx]
  · have h2 : Real.log x ≠ Real.log y := fun e => h (Real.log_injOn_pos hx hy e)
    rw [if_neg h2, if_neg h, Real.exp_log hx, Real.exp_log hy]

lemma pairTerm_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    pairTerm x y = (gdd (Real.log x) (Real.log y)) ^ 2 / (x + y) := by
  rw [gdd_log x y hx hy]
  unfold pairTerm
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    have h2 : Real.log x - Real.log y ≠ 0 := by
      intro e; apply h; exact Real.log_injOn_pos hx hy (sub_eq_zero.mp e)
    field_simp

lemma sum_sum_ite_pair (a b : d) (f : d → d → ℝ) :
    ∑ k, ∑ l, (if a = k ∧ b = l then f k l else 0) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma qfi_pairs {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (P : Finset (d × d)) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2}) :
    qfi (expFam (-(cfc Real.log (cd U (fun i => (p i : ℂ)))))
      (((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ)) 0 =
      ∑ x ∈ P, pairTerm (p x.1) (p x.2) := by
  rw [cfc_cd hU p Real.log]
  obtain ⟨X', hX'⟩ : ∃ X', X' = ((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ := ⟨_, rfl⟩
  rw [← hX']
  obtain ⟨A, hA⟩ : ∃ A, A = cd U (fun i => ((Real.log (p i) : ℝ) : ℂ)) := ⟨_, rfl⟩
  rw [← hA]
  set g : d × d → ℝ := fun x => gdd (Real.log (p x.1)) (Real.log (p x.2)) with hg
  set M : Matrix d d ℂ := ∑ x ∈ P, ((-(1 / 2) * g x : ℝ) : ℂ) • pm x.1 x.2 with hM
  have hE0 : NormedSpace.exp A = cd U (fun i => (p i : ℂ)) := by
    rw [hA, cd_exp hU]
    congr 1
    ext i
    rw [← Complex.ofReal_exp, Real.exp_log (hp i)]
  have hT0 : Matrix.trace (NormedSpace.exp A) = 1 := by
    rw [hE0, cd_trace hU]; exact_mod_cast hsum
  have hpath : ∀ θ : ℝ, -(((1 : ℝ) : ℂ) • (-A + (θ : ℂ) • X')) = A + (θ : ℂ) • (-X') := by
    intro θ
    rw [Complex.ofReal_one, one_smul, neg_add, neg_neg, smul_neg]
  have hF := hasDerivAt_exp_path A (-X')
  -- the derivative
  have hD : fderiv ℂ NormedSpace.exp A (-X') = U * M * Uᴴ := by
    rw [hX', map_neg, map_smul, map_sum]
    have h1 : ∀ x ∈ P, fderiv ℂ NormedSpace.exp A (U * pm x.1 x.2 * Uᴴ) =
        U * (((g x : ℝ) : ℂ) • pm x.1 x.2) * Uᴴ := by
      intro x hx
      rw [hA]
      exact fderiv_exp_pair hU (fun i => Real.log (p i)) x.1 x.2 (hne x hx)
    rw [Finset.sum_congr rfl h1, hM, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  have htrD : Matrix.trace (U * M * Uᴴ) = 0 := by
    rw [Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul, hM, Matrix.trace_sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Matrix.trace_smul, pm_trace _ _ (hne x hx), smul_zero]
  have hT : HasDerivAt (fun θ : ℝ => Matrix.trace (NormedSpace.exp (A + (θ : ℂ) • (-X'))))
      (Matrix.trace (U * M * Uᴴ)) 0 := by
    let tr : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
    have := tr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
    rw [hD] at this
    exact this
  have hγ0 : A + ((0 : ℝ) : ℂ) • (-X') = A := by simp
  have hmat : matDeriv (expFam (-A) X') 0 = U * M * Uᴴ := by
    ext i j
    have hEij : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • (-X')) i j)
        ((U * M * Uᴴ) i j) 0 := by
      let ent : Matrix d d ℂ →L[ℝ] ℂ :=
        LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
      have := ent.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF
      rw [hD] at this
      exact this
    have hT0' : Matrix.trace (NormedSpace.exp (A + ((0 : ℝ) : ℂ) • (-X'))) ≠ 0 := by
      rw [hγ0, hT0]; exact one_ne_zero
    have hgd := (hT.fun_inv hT0').fun_mul hEij
    have hfun : (fun θ : ℝ => expFam (-A) X' θ i j) =
        fun θ : ℝ => (Matrix.trace (NormedSpace.exp (A + (θ : ℂ) • (-X'))))⁻¹ *
          NormedSpace.exp (A + (θ : ℂ) • (-X')) i j := by
      funext θ
      simp only [expFam, gibbs, Matrix.smul_apply, smul_eq_mul]
      rw [hpath θ]
    unfold matDeriv
    rw [Matrix.of_apply, hfun, hgd.deriv, htrD, hγ0, hT0]
    simp
  unfold qfi
  rw [hmat]
  have h0 : expFam (-A) X' 0 = cd U (fun i => (p i : ℂ)) := by
    unfold expFam gibbs
    rw [hpath 0, hγ0, hT0, inv_one, one_smul, hE0]
  rw [h0, sld_basis hU p hp M]
  -- evaluate the sum
  have hMkl : ∀ k l, M k l = ((∑ x ∈ P, (-(1 / 2) * g x) * pq x.1 x.2 k l : ℝ) : ℂ) := by
    intro k l
    rw [hM, Matrix.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_apply, pm_apply_real, smul_eq_mul]
  have hsq : ∀ k l, ‖M k l‖ ^ 2 = ∑ x ∈ P, (-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l := by
    intro k l
    rw [hMkl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sq_sum_of_mul_zero]
    · refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_pow, pq_sq _ _ _ _ (hne x hx)]
    · intro x hx y hy hxy
      have := pq_mul_eq_zero P hdisj x y hx hy hxy k l
      calc (-(1 / 2) * g x * pq x.1 x.2 k l) * (-(1 / 2) * g y * pq y.1 y.2 k l)
          = (-(1 / 2) * g x) * (-(1 / 2) * g y) * (pq x.1 x.2 k l * pq y.1 y.2 k l) := by ring
        _ = 0 := by rw [this, mul_zero]
  simp only [hsq]
  have hpair : ∀ x ∈ P, ∑ k, ∑ l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) =
      pairTerm (p x.1) (p x.2) := by
    intro x hx
    have hab := hne x hx
    have hsplit : ∀ k l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) =
        (if x.1 = k ∧ x.2 = l then (g x) ^ 2 / (2 * (p k + p l)) else 0) +
          (if x.2 = k ∧ x.1 = l then (g x) ^ 2 / (2 * (p k + p l)) else 0) := by
      intro k l
      have hkl : p k + p l ≠ 0 := (add_pos (hp k) (hp l)).ne'
      unfold pq
      by_cases h1 : x.1 = k ∧ x.2 = l
      · have h2 : ¬ (x.2 = k ∧ x.1 = l) := fun h => hab (h1.1.trans h.1.symm)
        rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; field_simp; ring
      · by_cases h2 : x.2 = k ∧ x.1 = l
        · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]; field_simp; ring
        · rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; ring
    simp only [hsplit, Finset.sum_add_distrib]
    rw [sum_sum_ite_pair x.1 x.2 (fun k l => (g x) ^ 2 / (2 * (p k + p l))),
      sum_sum_ite_pair x.2 x.1 (fun k l => (g x) ^ 2 / (2 * (p k + p l))),
      pairTerm_eq _ _ (hp x.1) (hp x.2)]
    have hpos : 0 < p x.1 + p x.2 := add_pos (hp x.1) (hp x.2)
    rw [add_comm (p x.2) (p x.1)]
    field_simp
    ring
  have hswap : ∑ k, ∑ l, 2 * (∑ x ∈ P, (-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) =
      ∑ x ∈ P, ∑ k, ∑ l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) := by
    simp only [Finset.mul_sum, Finset.sum_div]
    calc _ = ∑ k, ∑ x ∈ P, ∑ l, 2 * ((-(1 / 2) * g x) ^ 2 * pq x.1 x.2 k l) / (p k + p l) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  exact Finset.sum_congr rfl hpair

end PairQFI

lemma pairTerm_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ pairTerm x y := by
  unfold pairTerm
  split_ifs
  · linarith
  · have : 0 < x + y := add_pos hx hy
    positivity

lemma chi_nonneg' {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) : 0 ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) := by
  have := chi_lower hU p hp hsum ∅
  simp only [Finset.sum_empty, zero_mul, Real.sqrt_zero] at this
  exact this

lemma chi_pairs {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ) (hp : ∀ i, 0 < p i)
    (hsum : ∑ i, p i = 1) (P : Finset (d × d)) (hne : ∀ x ∈ P, x.1 ≠ x.2)
    (hdisj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Disjoint ({x.1, x.2} : Finset d) {y.1, y.2}) :
    ∑ x ∈ P, pairTerm (p x.1) (p x.2) ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) ^ 2 := by
  have hchi0 := chi_nonneg' hU p hp hsum
  rcases P.eq_empty_or_nonempty with hP | hP
  · rw [hP, Finset.sum_empty]; positivity
  · have hherm : (((1 / 2 : ℝ) : ℂ) • ∑ x ∈ P, U * pm x.1 x.2 * Uᴴ).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, Complex.star_def, Complex.conj_ofReal]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, pm_conjTranspose,
        Matrix.mul_assoc]
    have hsn := seminorm_pairs hU P hP hne hdisj
    have hq := qfi_pairs hU p hp hsum P hne hdisj
    have hle : Real.sqrt (∑ x ∈ P, pairTerm (p x.1) (p x.2)) ≤
        chiTildeRho (cd U (fun i => (p i : ℂ))) := by
      unfold chiTildeRho
      apply le_csSup (chiSet_bdd hU p hp hsum)
      exact ⟨_, hherm, hsn, by rw [hq]⟩
    have hnn : 0 ≤ ∑ x ∈ P, pairTerm (p x.1) (p x.2) :=
      Finset.sum_nonneg fun x _ => pairTerm_nonneg _ _ (hp x.1) (hp x.2)
    calc ∑ x ∈ P, pairTerm (p x.1) (p x.2) = (Real.sqrt (∑ x ∈ P, pairTerm (p x.1) (p x.2))) ^ 2 :=
          (Real.sq_sqrt hnn).symm
      _ ≤ chiTildeRho (cd U (fun i => (p i : ℂ))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2

section DK

noncomputable local instance instNRmat4 : NormedRing (Matrix d d ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance instNAmat4 : NormedAlgebra ℂ (Matrix d d ℂ) :=
  Matrix.linftyOpNormedAlgebra

lemma gdd_symm (x y : ℝ) : gdd x y = gdd y x := by
  unfold gdd
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    have h1 : x - y ≠ 0 := sub_ne_zero.mpr h
    have h2 : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp
    ring

/-- Derivative of `exp` at a matrix diagonal in the basis `U`, in a direction supported on one
pair of entries: multiplication by the divided difference. -/
lemma fderiv_exp_supp {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (α : d → ℝ) (a b : d)
    (Cp : Matrix d d ℂ) (hsupp : ∀ i j, Cp i j ≠ 0 → (i = a ∧ j = b) ∨ (i = b ∧ j = a)) :
    fderiv ℂ NormedSpace.exp (cd U (fun i => (α i : ℂ))) (U * Cp * Uᴴ) =
      U * (((gdd (α a) (α b) : ℝ) : ℂ) • Cp) * Uᴴ := by
  obtain ⟨A, hA⟩ : ∃ A, A = cd U (fun i => (α i : ℂ)) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = U * Cp * Uᴴ := ⟨_, rfl⟩
  rw [← hA, ← hC]
  obtain ⟨D, hD⟩ : ∃ D, D = fderiv ℂ NormedSpace.exp A C := ⟨_, rfl⟩
  rw [← hD]
  have hF : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D 0 := by
    rw [hD]; exact hasDerivAt_exp_path A C
  have hUU : Uᴴ * U = 1 := conj_mul_unitary hU
  have hUU' : U * Uᴴ = 1 := unitary_mul_conj hU
  have hE0 : NormedSpace.exp A = cd U (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hA, cd_exp hU]
    congr 1
    ext i
    rw [Complex.ofReal_exp]
  suffices hs : Uᴴ * D * U = ((gdd (α a) (α b) : ℝ) : ℂ) • Cp by
    calc D = U * (Uᴴ * D * U) * Uᴴ := (conj_both hU D).symm
      _ = _ := by rw [hs]
  have hCd : Uᴴ * C * U = Cp := by rw [hC]; exact conjU_pm hU _
  have hAd : Uᴴ * A * U = diagonal (fun i => (α i : ℂ)) := by rw [hA]; exact conjU_cd hU _
  have hEd : Uᴴ * NormedSpace.exp A * U = diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) := by
    rw [hE0]; exact conjU_cd hU _
  have hconjC : ∀ M : Matrix d d ℂ, U * (Uᴴ * M * U) * Uᴴ = M := fun M => conj_both hU M
  by_cases heq : α a = α b
  · -- commuting case
    have hdiag_comm : diagonal (fun i => (α i : ℂ)) * Cp = Cp * diagonal (fun i => (α i : ℂ)) := by
      ext i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h0 : Cp i j = 0
      · rw [h0, mul_zero, zero_mul]
      · rcases hsupp i j h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [heq, mul_comm]
        · rw [heq, mul_comm]
    have hcomm : Commute A C := by
      show A * C = C * A
      have e1 : Uᴴ * (A * C) * U = Uᴴ * (C * A) * U := by
        rw [conjU_mul hU, conjU_mul hU, hAd, hCd, hdiag_comm]
      calc A * C = U * (Uᴴ * (A * C) * U) * Uᴴ := (hconjC _).symm
        _ = U * (Uᴴ * (C * A) * U) * Uᴴ := by rw [e1]
        _ = C * A := hconjC _
    have hF2 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C))
        (NormedSpace.exp A * C) 0 := by
      have h1 : (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) =
          fun θ : ℝ => NormedSpace.exp A * NormedSpace.exp ((θ : ℂ) • C) := by
        funext θ
        exact Matrix.exp_add_of_commute _ _ (hcomm.smul_right _)
      rw [h1]
      have h0 := hasDerivAt_exp_path (0 : Matrix d d ℂ) C
      have hz : fderiv ℂ NormedSpace.exp (0 : Matrix d d ℂ) = 1 :=
        (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix d d ℂ)).fderiv
      rw [hz] at h0
      have h3 := h0.const_mul (NormedSpace.exp A)
      simp only [zero_add] at h3
      exact h3
    have hDeq : D = NormedSpace.exp A * C := hF.unique hF2
    rw [hDeq, conjU_mul hU, hEd, hCd]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    unfold gdd
    rw [if_pos heq]
    by_cases h0 : Cp i j = 0
    · rw [h0, mul_zero, mul_zero]
    · rcases hsupp i j h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [heq]
  · -- non-commuting case
    have hab : a ≠ b := fun h => heq (by rw [h])
    have hγ := hasDerivAt_path A C
    have hcomθ : (fun θ : ℝ => (A + (θ : ℂ) • C) * NormedSpace.exp (A + (θ : ℂ) • C)) =
        fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C) * (A + (θ : ℂ) • C) := by
      funext θ
      exact ((Commute.refl (A + (θ : ℂ) • C)).exp_right).eq
    have hl := hγ.fun_mul hF
    have hr := hF.fun_mul hγ
    rw [hcomθ] at hl
    have hid := hl.unique hr
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hid
    have hid' : Cp * diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) +
        diagonal (fun i => (α i : ℂ)) * (Uᴴ * D * U) =
        (Uᴴ * D * U) * diagonal (fun i => (α i : ℂ)) +
          diagonal (fun i => ((Real.exp (α i) : ℝ) : ℂ)) * Cp := by
      have := congrArg (fun M => Uᴴ * M * U) hid
      simp only [Matrix.mul_add, Matrix.add_mul] at this
      rw [conjU_mul hU, conjU_mul hU, conjU_mul hU, conjU_mul hU, hCd, hAd, hEd] at this
      exact this
    have hflip : ∀ c : d, (c = a ∨ c = b) → (Uᴴ * D * U) =
        -(diagonal (fun i => if i = c then (-1 : ℂ) else 1) *
          (Uᴴ * D * U) * diagonal (fun i => if i = c then (-1 : ℂ) else 1)) := by
      intro c hc
      set S : Matrix d d ℂ := cd U (fun i => if i = c then (-1 : ℂ) else 1) with hS
      have hSS : S * S = 1 := by
        rw [hS, cd_mul hU]
        rw [show (fun i => (if i = c then (-1 : ℂ) else 1) * (if i = c then (-1 : ℂ) else 1)) =
          fun _ => (1 : ℂ) by ext i; split_ifs <;> norm_num]
        rw [cd_const hU, one_smul]
      have hSinv : S⁻¹ = S := Matrix.inv_eq_right_inv hSS
      have hSunit : IsUnit S := ⟨⟨S, S, hSS, hSS⟩, rfl⟩
      have hSA : S * A * S = A := by
        rw [hS, hA, cd_mul hU, cd_mul hU]
        congr 1
        ext i
        split_ifs <;> ring
      have hSC : S * C * S = -C := by
        have : Uᴴ * (S * C * S) * U = Uᴴ * (-C) * U := by
          rw [conjU_mul hU, conjU_mul hU, hCd, hS, conjU_cd hU, Matrix.mul_neg, Matrix.neg_mul, hCd]
          ext i j
          rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
          by_cases h0 : Cp i j = 0
          · rw [h0]; simp
          · have hij := hsupp i j h0
            rcases hc with rfl | rfl
            · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hab, Ne.symm hab]
              · simp [hab, Ne.symm hab]
            · rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp [hab, Ne.symm hab]
              · simp [hab, Ne.symm hab]
        calc S * C * S = U * (Uᴴ * (S * C * S) * U) * Uᴴ := (hconjC _).symm
          _ = U * (Uᴴ * (-C) * U) * Uᴴ := by rw [this]
          _ = -C := hconjC _
      have hfun : (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) =
          fun θ : ℝ => S * NormedSpace.exp (A + (θ : ℂ) • C) * S := by
        funext θ
        have h1 : A + ((-θ : ℝ) : ℂ) • C = S * (A + (θ : ℂ) • C) * S⁻¹ := by
          rw [hSinv, Matrix.mul_add, Matrix.add_mul, hSA, Matrix.mul_smul, Matrix.smul_mul, hSC]
          push_cast
          rw [neg_smul, smul_neg]
        rw [h1, Matrix.exp_conj S _ hSunit, hSinv]
      have hneg : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + ((-θ : ℝ) : ℂ) • C)) (-D) 0 := by
        have h0 : HasDerivAt (fun θ : ℝ => NormedSpace.exp (A + (θ : ℂ) • C)) D (-(0 : ℝ)) := by
          rw [neg_zero]; exact hF
        refine (h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv ?_
        simp
      have hconj := (hF.const_mul S).mul_const S
      rw [hfun] at hneg
      have hDS := hneg.unique hconj
      have := congrArg (fun M => Uᴴ * M * U) hDS
      rw [conjU_mul hU, conjU_mul hU, hS, conjU_cd hU] at this
      rw [Matrix.mul_neg, Matrix.neg_mul] at this
      rw [← this, neg_neg]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul]
    have hid_ij := congrFun (congrFun hid' i) j
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at hid_ij
    unfold gdd
    rw [if_neg heq]
    by_cases hon : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rcases hon with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hne' : (α i : ℂ) - (α j : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast sub_eq_zero.mp h
        push_cast at hid_ij ⊢
        field_simp
        linear_combination hid_ij
      · have hne' : (α j : ℂ) - (α i : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast sub_eq_zero.mp h
        have hne'' : (α i : ℂ) - (α j : ℂ) ≠ 0 := by
          intro h; apply heq; exact_mod_cast (sub_eq_zero.mp h).symm
        push_cast at hid_ij ⊢
        field_simp
        linear_combination -hid_ij
    · have hC0 : Cp i j = 0 := by
        by_contra h0; exact hon (hsupp i j h0)
      rw [hC0, mul_zero]
      push Not at hon
      by_cases hib : i ≠ b ∧ j ≠ b
      · have hf := congrFun (congrFun (hflip b (Or.inr rfl)) i) j
        simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          if_neg hib.1, if_neg hib.2, one_mul, mul_one] at hf
        linear_combination hf / 2
      · have hib' : i = b ∨ j = b := by
          by_contra hcon; push Not at hcon; exact hib hcon
        have hia : i ≠ a ∧ j ≠ a := by
          constructor
          · intro hia
            rcases hib' with h | h
            · exact hab (hia.symm.trans h)
            · exact hon.1 hia h
          · intro hja
            rcases hib' with h | h
            · exact hon.2 h hja
            · exact hab (hja.symm.trans h)
        have hf := congrFun (congrFun (hflip a (Or.inl rfl)) i) j
        simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
          if_neg hia.1, if_neg hia.2, one_mul, mul_one] at hf
        linear_combination hf / 2

/-- Daleckii–Krein formula: the derivative of `exp` at `U diag(α) U†` acts in the eigenbasis as
the Hadamard product with the divided differences of `exp`. -/
lemma fderiv_exp_DK {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (α : d → ℝ)
    (N : Matrix d d ℂ) :
    fderiv ℂ NormedSpace.exp (cd U (fun i => (α i : ℂ))) (U * N * Uᴴ) =
      U * (Matrix.of fun i j => ((gdd (α i) (α j) : ℝ) : ℂ) * N i j) * Uᴴ := by
  have hN : U * N * Uᴴ = ∑ i, ∑ j, U * Matrix.single i j (N i j) * Uᴴ := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single N]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hR : U * (Matrix.of fun i j => ((gdd (α i) (α j) : ℝ) : ℂ) * N i j) * Uᴴ =
      ∑ i, ∑ j, U * ((((gdd (α i) (α j)) : ℝ) : ℂ) • Matrix.single i j (N i j)) * Uᴴ := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.of fun i j => ((gdd (α i) (α j) : ℝ) : ℂ) * N i j)]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, Matrix.of_apply, smul_eq_mul]
  rw [hN, map_sum, hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply fderiv_exp_supp hU α i j
  intro k l hkl
  left
  rw [Matrix.single_apply] at hkl
  by_contra hcon
  apply hkl
  rw [if_neg (fun h => hcon ⟨h.1.symm, h.2.symm⟩)]

lemma hasDerivAt_curve (X : ℝ → Matrix d d ℂ) (θ : ℝ)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) θ) :
    HasDerivAt X (matDeriv X θ) θ := by
  have hX : X = fun x => ∑ i, ∑ j, (X x i j) • Matrix.single i j (1 : ℂ) := by
    funext x
    conv_lhs => rw [Matrix.matrix_eq_sum_single (X x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hD : matDeriv X θ = ∑ i, ∑ j, (deriv (fun x => X x i j) θ) • Matrix.single i j (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (matDeriv X θ)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [hD]
  conv => enter [1]; rw [hX]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  exact (hdiff i j).hasDerivAt.smul_const (Matrix.single i j (1 : ℂ))

lemma gdd_log_scale (T x y : ℝ) (hT : 0 < T) (hx : 0 < x) (hy : 0 < y) :
    gdd (Real.log (T * x)) (Real.log (T * y)) = T * gdd (Real.log x) (Real.log y) := by
  rw [gdd_log _ _ (mul_pos hT hx) (mul_pos hT hy), gdd_log x y hx hy]
  by_cases h : x = y
  · subst h; simp
  · have h' : T * x ≠ T * y := fun e => h (mul_left_cancel₀ hT.ne' e)
    rw [if_neg h', if_neg h, Real.log_mul hT.ne' hx.ne', Real.log_mul hT.ne' hy.ne']
    have h2 : Real.log x - Real.log y ≠ 0 := by
      intro e; apply h; exact Real.log_injOn_pos hx hy (sub_eq_zero.mp e)
    rw [show Real.log T + Real.log x - (Real.log T + Real.log y) = Real.log x - Real.log y by ring]
    field_simp

lemma Lfun_eq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Lfun x y = 2 * (gdd (Real.log x) (Real.log y)) ^ 2 / (x + y) := by
  rw [gdd_log x y hx hy]
  unfold Lfun
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, if_pos rfl]
    field_simp
    ring
  · rw [if_neg h, if_neg h]
    have h2 : Real.log x - Real.log y ≠ 0 := by
      intro e; apply h; exact Real.log_injOn_pos hx hy (sub_eq_zero.mp e)
    field_simp

lemma matDeriv_isHermitian (X : ℝ → Matrix d d ℂ) (θ : ℝ) (hX : ∀ x, (X x).IsHermitian)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) θ) : (matDeriv X θ).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold matDeriv
  rw [Matrix.of_apply, Matrix.of_apply]
  have h1 : (fun x => X x i j) = fun x => star (X x j i) := by
    funext x
    have := congrFun (congrFun (hX x) i) j
    rw [Matrix.conjTranspose_apply] at this
    exact this.symm
  rw [h1]
  exact ((hdiff j i).hasDerivAt.star.deriv).symm

lemma qfi_gibbs_curve (X : ℝ → Matrix d d ℂ) (θ : ℝ) (hX : ∀ x, (X x).IsHermitian)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) θ)
    (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (p : d → ℝ)
    (hdiag : gibbs 1 (X θ) = U * diagonal (fun i => (p i : ℂ)) * Uᴴ) :
    qfi (fun x => gibbs 1 (X x)) θ =
      ∑ i, ∑ j, Lfun (p i) (p j) * ‖(Uᴴ * matDeriv X θ * U) i j‖ ^ 2 -
        (∑ i, p i * ((Uᴴ * matDeriv X θ * U) i i).re) ^ 2 := by
  rcases isEmpty_or_nonempty d with hd | hd
  · unfold qfi sldMetric
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs <;> simp
  have hdiag' : gibbs 1 (X θ) = cd U (fun i => (p i : ℂ)) := hdiag
  -- spectral data of `X θ`
  have hY := hX θ
  have hW : (hY.eigenvectorUnitary : Matrix d d ℂ) ∈ unitaryGroup d ℂ := hY.eigenvectorUnitary.2
  have hspec : X θ = cd (hY.eigenvectorUnitary : Matrix d d ℂ)
      (fun i => ((hY.eigenvalues i : ℝ) : ℂ)) := by
    have := hY.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  obtain ⟨W, hWdef⟩ : ∃ W, W = (hY.eigenvectorUnitary : Matrix d d ℂ) := ⟨_, rfl⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = hY.eigenvalues := ⟨_, rfl⟩
  rw [← hWdef, ← hμdef] at hspec
  rw [← hWdef] at hW
  have hneg : -X θ = cd W (fun i => ((-μ i : ℝ) : ℂ)) := by
    rw [hspec, cd_neg]
    congr 1; ext i; push_cast; ring
  obtain ⟨E0, hE0⟩ : ∃ E0, E0 = NormedSpace.exp (-X θ) := ⟨_, rfl⟩
  have hE0W : E0 = cd W (fun i => ((Real.exp (-μ i) : ℝ) : ℂ)) := by
    rw [hE0, hneg, cd_exp hW]
    congr 1; ext i; rw [Complex.ofReal_exp]
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, Real.exp (-μ i) := ⟨_, rfl⟩
  have hTc : Matrix.trace E0 = (T : ℂ) := by
    rw [hT, hE0W, cd_trace hW]
    push_cast
    rfl
  have hTpos : 0 < T := by
    rw [hT]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨Classical.arbitrary d, Finset.mem_univ _⟩
  have hTne : (T : ℂ) ≠ 0 := by exact_mod_cast hTpos.ne'
  have hgibx : ∀ x, gibbs 1 (X x) =
      (Matrix.trace (NormedSpace.exp (-X x)))⁻¹ • NormedSpace.exp (-X x) := by
    intro x; unfold gibbs; rw [Complex.ofReal_one, one_smul]
  have hgib : gibbs 1 (X θ) = (T : ℂ)⁻¹ • E0 := by
    rw [hgibx θ, ← hE0, hTc]
  have hE0U : E0 = cd U (fun i => (((T * p i) : ℝ) : ℂ)) := by
    have h1 : E0 = (T : ℂ) • gibbs 1 (X θ) := by
      rw [hgib, smul_smul, mul_inv_cancel₀ hTne, one_smul]
    rw [h1, hdiag', cd_smul]
    congr 1; ext i; push_cast; ring
  -- positivity of the populations
  have hPD : E0.PosDef := by
    rw [hE0W]; exact cd_posDef hW _ (fun i => Real.exp_pos _)
  have hp : ∀ i, 0 < p i := by
    intro i
    have hne : U *ᵥ Pi.single i (1 : ℂ) ≠ 0 := by
      intro h0
      have := congrArg (fun v => Uᴴ *ᵥ v) h0
      simp only [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      have h1 := congrFun this i
      simp at h1
    have h := hPD.dotProduct_mulVec_pos hne
    rw [hE0U, cd_quad_col hU] at h
    have : (0 : ℝ) < T * p i := by exact_mod_cast h
    exact pos_of_mul_pos_right this hTpos.le
  have hsum : ∑ i, p i = 1 := by
    have h1 := congrArg Matrix.trace hgib
    rw [hdiag', cd_trace hU, Matrix.trace_smul, hTc, smul_eq_mul, inv_mul_cancel₀ hTne] at h1
    exact_mod_cast h1
  -- the logarithm of the state
  have hA : -X θ = cd U (fun i => ((Real.log (T * p i) : ℝ) : ℂ)) := by
    have h1 : cfc Real.log E0 = -X θ := by
      have := cfc_cd hW (fun i => Real.exp (-μ i)) Real.log
      beta_reduce at this
      rw [hE0W, this, hneg]
      congr 1; ext i; rw [Real.log_exp]
    have h2 : cfc Real.log E0 = cd U (fun i => ((Real.log (T * p i) : ℝ) : ℂ)) := by
      have := cfc_cd hU (fun i => T * p i) Real.log
      beta_reduce at this
      rw [hE0U, this]
    rw [← h1, h2]
  -- the derivative of the curve
  obtain ⟨X', hX'⟩ : ∃ X', X' = matDeriv X θ := ⟨_, rfl⟩
  rw [← hX']
  obtain ⟨N, hN⟩ : ∃ N, N = Uᴴ * X' * U := ⟨_, rfl⟩
  rw [← hN]
  have hX'N : X' = U * N * Uᴴ := by rw [hN]; exact (conj_both hU X').symm
  have hcurve : HasDerivAt X X' θ := by rw [hX']; exact hasDerivAt_curve X θ hdiff
  have hNherm : N.IsHermitian := by
    have h1 : X'.IsHermitian := by rw [hX']; exact matDeriv_isHermitian X θ hX hdiff
    unfold Matrix.IsHermitian at h1 ⊢
    rw [hN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h1,
      Matrix.mul_assoc]
  have hNdiag : ∀ k, N k k = ((N k k).re : ℂ) := by
    intro k
    have h1 := congrFun (congrFun hNherm k) k
    rw [Matrix.conjTranspose_apply] at h1
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im]
      have h2 := congrArg Complex.im h1
      rw [Complex.star_def, Complex.conj_im] at h2
      linarith
  have hFneg : HasDerivAt (fun x => -X x) (-X') θ := hcurve.neg
  have hL0 := ((NormedSpace.exp_analytic (𝕂 := ℂ) (-X θ)).differentiableAt).hasFDerivAt
  have hL := hL0.restrictScalars ℝ
  obtain ⟨Dm, hDm⟩ : ∃ Dm, Dm = fderiv ℂ NormedSpace.exp (-X θ) (-X') := ⟨_, rfl⟩
  have hEd : HasDerivAt (fun x => NormedSpace.exp (-X x)) Dm θ := by
    rw [hDm]; exact hL.comp_hasDerivAt θ hFneg
  set g : d → d → ℝ := fun i j => gdd (Real.log (p i)) (Real.log (p j)) with hg
  have hgdiag : ∀ k, g k k = p k := by
    intro k
    simp only [hg, gdd, if_true]
    exact Real.exp_log (hp k)
  have hDmG : Dm = U * (Matrix.of fun k l => -(((T * g k l) : ℝ) : ℂ) * N k l) * Uᴴ := by
    have hDK := fderiv_exp_DK hU (fun i => Real.log (T * p i)) (-N)
    beta_reduce at hDK
    rw [hDm, hA, hX'N, ← Matrix.neg_mul, ← Matrix.mul_neg, hDK]
    congr 2
    ext k l
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.neg_apply,
      gdd_log_scale T _ _ hTpos (hp k) (hp l)]
    push_cast
    ring
  set nbar : ℝ := ∑ j, p j * (N j j).re with hnbar
  have htrDm : Matrix.trace Dm = -(((T * nbar) : ℝ) : ℂ) := by
    rw [hDmG, Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, hgdiag]
    rw [hnbar]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hNdiag k]
    simp only [Complex.ofReal_re]
    ring
  have hE0' : NormedSpace.exp (-X θ) = cd U (fun i => (((T * p i) : ℝ) : ℂ)) := by
    rw [← hE0U, hE0]
  have hT0 : Matrix.trace (NormedSpace.exp (-X θ)) = (T : ℂ) := by rw [← hE0, hTc]
  -- the derivative of the family
  have hEij : ∀ i j, HasDerivAt (fun x => NormedSpace.exp (-X x) i j) (Dm i j) θ := by
    intro i j
    let ent : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    exact ent.hasFDerivAt.comp_hasDerivAt θ hEd
  have hTr : HasDerivAt (fun x => Matrix.trace (NormedSpace.exp (-X x))) (Matrix.trace Dm) θ := by
    let tr : Matrix d d ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap (Matrix.traceLinearMap d ℝ ℂ)
    exact tr.hasFDerivAt.comp_hasDerivAt θ hEd
  set M : Matrix d d ℂ := Matrix.of fun k l => -((g k l : ℝ) : ℂ) * N k l +
    (if k = l then ((p k * nbar : ℝ) : ℂ) else 0) with hM
  have hmat : matDeriv (fun x => gibbs 1 (X x)) θ = U * M * Uᴴ := by
    have h1 : matDeriv (fun x => gibbs 1 (X x)) θ =
        (-(Matrix.trace Dm) / (T : ℂ) ^ 2) • NormedSpace.exp (-X θ) + (T : ℂ)⁻¹ • Dm := by
      ext i j
      have hT0' : Matrix.trace (NormedSpace.exp (-X θ)) ≠ 0 := by rw [hT0]; exact hTne
      have hgd := (hTr.fun_inv hT0').fun_mul (hEij i j)
      have hfun : (fun x => gibbs 1 (X x) i j) = fun x =>
          (Matrix.trace (NormedSpace.exp (-X x)))⁻¹ * NormedSpace.exp (-X x) i j := by
        funext x; rw [hgibx x, Matrix.smul_apply, smul_eq_mul]
      unfold matDeriv
      rw [Matrix.of_apply, hfun, hgd.deriv, hT0]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      try ring
    have e1 : ∀ (c : ℂ) (Z : Matrix d d ℂ), c • (U * Z * Uᴴ) = U * (c • Z) * Uᴴ := by
      intro c Z; rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, htrDm, hE0', hDmG]
    unfold cd
    rw [e1, e1, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext k l
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      Matrix.of_apply, hM]
    split_ifs with hkl
    · subst hkl
      field_simp
      push_cast
      ring
    · field_simp
      push_cast
      ring
  unfold qfi
  beta_reduce
  rw [hmat, hdiag', sld_basis hU p hp M]
  -- the final algebra
  have hentry : ∀ k l, 2 * ‖M k l‖ ^ 2 / (p k + p l) =
      Lfun (p k) (p l) * ‖N k l‖ ^ 2 +
        (if k = l then p k * (nbar - (N k k).re) ^ 2 - p k * (N k k).re ^ 2 else 0) := by
    intro k l
    rw [Lfun_eq _ _ (hp k) (hp l)]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl]
      have hMk : M k k = ((p k * (nbar - (N k k).re) : ℝ) : ℂ) := by
        rw [hM, Matrix.of_apply, if_pos rfl, hgdiag k]
        conv_lhs => rw [hNdiag k]
        push_cast
        ring
      have hgk : gdd (Real.log (p k)) (Real.log (p k)) = p k := hgdiag k
      have hnorm : ‖N k k‖ ^ 2 = (N k k).re ^ 2 := by
        conv_lhs => rw [hNdiag k]
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [hMk, hgk, hnorm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hpk := hp k
      field_simp
      ring
    · rw [if_neg hkl]
      have hMk : M k l = -((g k l : ℝ) : ℂ) * N k l := by
        rw [hM, Matrix.of_apply, if_neg hkl, add_zero]
      rw [hMk, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
  simp only [hentry, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hfin : ∑ k, (p k * (nbar - (N k k).re) ^ 2 - p k * (N k k).re ^ 2) = -nbar ^ 2 := by
    have e : ∀ k, p k * (nbar - (N k k).re) ^ 2 - p k * (N k k).re ^ 2 =
        nbar ^ 2 * p k - 2 * nbar * (p k * (N k k).re) := by intro k; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    rw [← hnbar]
    ring
  rw [hfin]
  ring

end DK

/-! ### Qubit tools -/

lemma two_log_le (x : ℝ) (hx : 1 ≤ x) : 2 * Real.log x ≤ x - x⁻¹ := by
  let f : ℝ → ℝ := fun y => y - y⁻¹ - 2 * Real.log y
  have hcont : ContinuousOn f (Set.Ici 1) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.sub continuousOn_id
      exact continuousOn_inv₀.mono (fun y hy => by simp at hy ⊢; linarith)
    · apply ContinuousOn.mul continuousOn_const
      exact Real.continuousOn_log.mono (fun y hy => by simp at hy ⊢; linarith)
  have hderiv : ∀ y ∈ interior (Set.Ici (1 : ℝ)), HasDerivAt f ((1 - y⁻¹) ^ 2) y := by
    intro y hy
    rw [interior_Ici] at hy
    have hy0 : y ≠ 0 := by simp at hy; linarith
    have h1 := ((hasDerivAt_id y).sub (hasDerivAt_inv hy0)).sub
      ((Real.hasDerivAt_log hy0).const_mul 2)
    refine h1.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hcont
    · intro y hy
      exact (hderiv y hy).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hderiv y hy).deriv]
      positivity
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [f, inv_one, sub_self, Real.log_one, mul_zero] at h
  linarith

lemma log_sq_le (t : ℝ) (ht : 0 < t) : t * Real.log t ^ 2 ≤ (t - 1) ^ 2 := by
  -- reduce to t ≥ 1
  have key : ∀ t : ℝ, 1 ≤ t → t * Real.log t ^ 2 ≤ (t - 1) ^ 2 := by
    intro t ht1
    have hs := two_log_le (Real.sqrt t) (by rw [Real.one_le_sqrt]; exact ht1)
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
    have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hlog : Real.log t = 2 * Real.log (Real.sqrt t) := by
      conv_lhs => rw [← hst]
      rw [Real.log_pow]; push_cast; ring
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1
    have h1 : Real.log t ≤ (t - 1) / Real.sqrt t := by
      rw [hlog, le_div_iff₀ hspos]
      have : Real.sqrt t - (Real.sqrt t)⁻¹ = (t - 1) / Real.sqrt t := by
        field_simp
        rw [hst]
      rw [this, le_div_iff₀ hspos] at hs
      linarith
    have h2 : Real.log t * Real.sqrt t ≤ t - 1 := by
      rwa [le_div_iff₀ hspos] at h1
    have h3 : (Real.log t * Real.sqrt t) ^ 2 ≤ (t - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    calc t * Real.log t ^ 2 = (Real.log t * Real.sqrt t) ^ 2 := by rw [mul_pow, hst]; ring
      _ ≤ _ := h3
  by_cases h1 : 1 ≤ t
  · exact key t h1
  · push Not at h1
    have h2 := key t⁻¹ (by rw [le_inv_comm₀ one_pos ht, inv_one]; exact h1.le)
    rw [Real.log_inv, neg_sq] at h2
    have htt : t⁻¹ - 1 = (1 - t) / t := by field_simp
    rw [htt, div_pow] at h2
    have : t⁻¹ * Real.log t ^ 2 * t ^ 2 ≤ (1 - t) ^ 2 := by
      rwa [le_div_iff₀ (by positivity)] at h2
    calc t * Real.log t ^ 2 = t⁻¹ * Real.log t ^ 2 * t ^ 2 := by field_simp
      _ ≤ (1 - t) ^ 2 := this
      _ = (t - 1) ^ 2 := by ring

lemma pq_le_q (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    p * (1 - p) ≤ (if p = 1 / 2 then 1 / 4
      else (2 * p - 1) ^ 2 / (Real.log p - Real.log (1 - p)) ^ 2) := by
  split_ifs with h
  · subst h; norm_num
  · have h1p : 0 < 1 - p := by linarith
    have hne : p ≠ 1 - p := by intro e; apply h; linarith
    have hL : Real.log p - Real.log (1 - p) ≠ 0 := by
      intro e; apply hne; exact Real.log_injOn_pos hp0 h1p (sub_eq_zero.mp e)
    rw [le_div_iff₀ (by positivity)]
    -- with t = p / (1 - p)
    set t := p / (1 - p) with ht
    have htpos : 0 < t := div_pos hp0 h1p
    have hlt : Real.log t = Real.log p - Real.log (1 - p) := Real.log_div hp0.ne' h1p.ne'
    have hkey := log_sq_le t htpos
    rw [hlt] at hkey
    have e1 : t - 1 = (2 * p - 1) / (1 - p) := by rw [ht]; field_simp; ring
    rw [e1, div_pow] at hkey
    rw [ht] at hkey
    have h2 : p / (1 - p) * (Real.log p - Real.log (1 - p)) ^ 2 * (1 - p) ^ 2 ≤ (2 * p - 1) ^ 2 := by
      rwa [le_div_iff₀ (by positivity)] at hkey
    calc p * (1 - p) * (Real.log p - Real.log (1 - p)) ^ 2
        = p / (1 - p) * (Real.log p - Real.log (1 - p)) ^ 2 * (1 - p) ^ 2 := by
          field_simp
      _ ≤ _ := h2

lemma rayleigh_le_lamMax (A : Matrix d d ℂ) (hA : A.IsHermitian) (v : d → ℂ)
    (hv : star v ⬝ᵥ v = 1) : (star v ⬝ᵥ (A *ᵥ v)).re ≤ lamMax A ∧
      lamMin A ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
  have hspec : A = cd (hA.eigenvectorUnitary : Matrix d d ℂ) (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hV := hA.eigenvectorUnitary.2
  have hne : (Finset.univ : Finset d).Nonempty := by
    rcases isEmpty_or_nonempty d with h | h
    · exfalso; simp [dotProduct, Finset.univ_eq_empty] at hv
    · exact Finset.univ_nonempty
  obtain ⟨k0, -, hk0⟩ := Finset.exists_min_image Finset.univ hA.eigenvalues hne
  obtain ⟨k1, -, hk1⟩ := Finset.exists_max_image Finset.univ hA.eigenvalues hne
  have hb := rayleigh_bounds _ hV hA.eigenvalues k0 k1 (fun k => hk0 k (Finset.mem_univ _))
    (fun k => hk1 k (Finset.mem_univ _))
  rw [← hspec] at hb
  have hmem : (star v ⬝ᵥ (A *ᵥ v)).re ∈ rayleighSet A := ⟨v, hv, rfl⟩
  unfold lamMax lamMin
  exact ⟨le_csSup hb.2.bddAbove hmem, csInf_le hb.1.bddBelow hmem⟩

lemma herm_diag_real {n : Type} [Fintype n] (N : Matrix n n ℂ) (hN : N.IsHermitian) (k : n) :
    N k k = ((N k k).re : ℂ) := by
  have h1 := congrFun (congrFun hN k) k
  rw [Matrix.conjTranspose_apply] at h1
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have h2 := congrArg Complex.im h1
    rw [Complex.star_def, Complex.conj_im] at h2
    linarith

lemma qubit_seminorm_ge {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N.IsHermitian) :
    ((N 0 0).re - (N 1 1).re) ^ 2 + 4 * ‖N 0 1‖ ^ 2 ≤ specSeminorm (U * N * Uᴴ) ^ 2 := by
  set a := (N 0 0).re with ha
  set b := (N 1 1).re with hb
  set z := N 0 1 with hz
  have hA : (U * N * Uᴴ).IsHermitian := by
    unfold Matrix.IsHermitian at hN ⊢
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hN, Matrix.mul_assoc]
  have hN00 : N 0 0 = (a : ℂ) := herm_diag_real N hN 0
  have hN11 : N 1 1 = (b : ℂ) := herm_diag_real N hN 1
  have hN10 : N 1 0 = (starRingEnd ℂ) z := by
    have h1 := congrFun (congrFun hN 1) 0
    rw [Matrix.conjTranspose_apply] at h1
    rw [← h1, hz, Complex.star_def]
  set r := Real.sqrt ((a - b) ^ 2 + 4 * ‖z‖ ^ 2) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = (a - b) ^ 2 + 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le hr0 with hr' | hr'
  · rw [← hrsq, ← hr']
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  -- angles
  set c := (a - b) / r with hc
  have hc2 : c ^ 2 ≤ 1 := by
    rw [hc, div_pow, div_le_one (by positivity), hrsq]
    nlinarith [sq_nonneg ‖z‖]
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (c + 1), sq_nonneg (c - 1)]
  set ψ := Real.arccos c with hψ
  have hcos : Real.cos ψ = c := Real.cos_arccos hc1.1 hc1.2
  have hsin : Real.sin ψ = 2 * ‖z‖ / r := by
    rw [hψ, Real.sin_arccos]
    have h1 : 1 - c ^ 2 = (2 * ‖z‖ / r) ^ 2 := by
      rw [hc, div_pow, div_pow]
      field_simp
      rw [hrsq]
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  set φ := ψ / 2 with hφ
  have hψφ : ψ = 2 * φ := by rw [hφ]; ring
  have hd1 : Real.cos φ ^ 2 - Real.sin φ ^ 2 = c := by
    rw [← hcos, hψφ, Real.cos_two_mul, Real.cos_sq']
    ring
  have hd2 : 2 * Real.sin φ * Real.cos φ = 2 * ‖z‖ / r := by
    rw [← hsin, hψφ, Real.sin_two_mul]
  -- the phase
  set u : ℂ := if z = 0 then 1 else (starRingEnd ℂ) z / (‖z‖ : ℂ) with hu
  have hzu : z * u = (‖z‖ : ℂ) := by
    rw [hu]
    split_ifs with h0
    · rw [h0]; simp
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
      rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  have huu : (starRingEnd ℂ) u * u = 1 := by
    rw [hu]
    split_ifs with h0
    · simp
    · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
      rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  have huz : (starRingEnd ℂ) u * (starRingEnd ℂ) z = (‖z‖ : ℂ) := by
    rw [← map_mul, mul_comm, hzu, Complex.conj_ofReal]
  -- Rayleigh quotients of the test vectors
  have hR : ∀ x y : ℝ, star (![(x : ℂ), (y : ℂ) * u]) ⬝ᵥ (N *ᵥ ![(x : ℂ), (y : ℂ) * u]) =
      ((x ^ 2 * a + y ^ 2 * b + 2 * x * y * ‖z‖ : ℝ) : ℂ) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [hN00, hN11, hN10, ← hz]
    push_cast
    linear_combination (x * y : ℂ) * hzu + (x * y : ℂ) * huz + ((y : ℂ) ^ 2 * b) * huu
  have hunit : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      star (![(x : ℂ), (y : ℂ) * u]) ⬝ᵥ ![(x : ℂ), (y : ℂ) * u] = 1 := by
    intro x y hxy
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, map_mul, Complex.conj_ofReal]
    have : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) = 1 := by exact_mod_cast hxy
    linear_combination ((y : ℂ) ^ 2) * huu + this
  have hRU : ∀ w : Fin 2 → ℂ, star (U *ᵥ w) ⬝ᵥ ((U * N * Uᴴ) *ᵥ (U *ᵥ w)) = star w ⬝ᵥ (N *ᵥ w) := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul]
    have : Uᴴ * (U * N * Uᴴ * U) = N := by
      rw [show U * N * Uᴴ * U = U * N * (Uᴴ * U) by simp only [Matrix.mul_assoc],
        conj_mul_unitary hU, Matrix.mul_one, ← Matrix.mul_assoc, conj_mul_unitary hU, Matrix.one_mul]
    rw [this, ← Matrix.dotProduct_mulVec]
  have hunitU : ∀ w : Fin 2 → ℂ, star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = star w ⬝ᵥ w := by
    intro w
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul,
      conj_mul_unitary hU, Matrix.vecMul_one]
  have hsc1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq φ
  have hsc2 : (-Real.sin φ) ^ 2 + Real.cos φ ^ 2 = 1 := by rw [neg_sq]; exact Real.sin_sq_add_cos_sq φ
  have h1 := (rayleigh_le_lamMax _ hA (U *ᵥ ![(Real.cos φ : ℂ), (Real.sin φ : ℂ) * u])
    (by rw [hunitU]; exact hunit _ _ hsc1)).1
  have h2 := (rayleigh_le_lamMax _ hA (U *ᵥ ![((-Real.sin φ : ℝ) : ℂ), (Real.cos φ : ℂ) * u])
    (by rw [hunitU]; exact hunit _ _ hsc2)).2
  rw [hRU, hR, Complex.ofReal_re] at h1 h2
  have hsn : r ≤ specSeminorm (U * N * Uᴴ) := by
    unfold specSeminorm
    have e : r = (Real.cos φ ^ 2 * a + Real.sin φ ^ 2 * b + 2 * Real.cos φ * Real.sin φ * ‖z‖) -
        ((-Real.sin φ) ^ 2 * a + Real.cos φ ^ 2 * b + 2 * (-Real.sin φ) * Real.cos φ * ‖z‖) := by
      have e2 : (Real.cos φ ^ 2 * a + Real.sin φ ^ 2 * b + 2 * Real.cos φ * Real.sin φ * ‖z‖) -
          ((-Real.sin φ) ^ 2 * a + Real.cos φ ^ 2 * b + 2 * (-Real.sin φ) * Real.cos φ * ‖z‖) =
          (Real.cos φ ^ 2 - Real.sin φ ^ 2) * (a - b) + 2 * (2 * Real.sin φ * Real.cos φ) * ‖z‖ := by
        ring
      rw [e2, hd1, hd2, hc]
      field_simp
      rw [hrsq]
      ring
    linarith
  calc (a - b) ^ 2 + 4 * ‖z‖ ^ 2 = r ^ 2 := hrsq.symm
    _ ≤ specSeminorm (U * N * Uᴴ) ^ 2 := pow_le_pow_left₀ hr0 hsn 2

lemma Lfun_symm (x y : ℝ) : Lfun x y = Lfun y x := by
  unfold Lfun
  by_cases h : x = y
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]
    ring

lemma qfi_qubit {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ unitaryGroup (Fin 2) ℂ) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (X' : Matrix (Fin 2) (Fin 2) ℂ) (hX' : X'.IsHermitian) :
    qfi (expFam (-(cfc Real.log (cd U (fun i => ((![p, 1 - p] i : ℝ) : ℂ))))) X') 0 =
      p * (1 - p) * (((Uᴴ * X' * U) 0 0).re - ((Uᴴ * X' * U) 1 1).re) ^ 2 +
        2 * Lfun p (1 - p) * ‖(Uᴴ * X' * U) 0 1‖ ^ 2 := by
  obtain ⟨pv, hpv⟩ : ∃ pv : Fin 2 → ℝ, pv = ![p, 1 - p] := ⟨_, rfl⟩
  rw [← hpv]
  have hpv0 : pv 0 = p := by rw [hpv]; rfl
  have hpv1 : pv 1 = 1 - p := by rw [hpv]; rfl
  have hpos : ∀ i, 0 < pv i := by
    intro i; fin_cases i
    · show 0 < pv 0; rw [hpv0]; exact hp0
    · show 0 < pv 1; rw [hpv1]; linarith
  have hsum : ∑ i, pv i = 1 := by rw [Fin.sum_univ_two, hpv0, hpv1]; ring
  rw [cfc_cd hU pv Real.log]
  obtain ⟨X0, hX0⟩ : ∃ X0, X0 = -(cd U (fun i => ((Real.log (pv i) : ℝ) : ℂ))) := ⟨_, rfl⟩
  rw [← hX0]
  have hX0cd : X0 = cd U (fun i => ((-Real.log (pv i) : ℝ) : ℂ)) := by
    rw [hX0, cd_neg]; congr 1; ext i; push_cast; ring
  have hX0h : X0.IsHermitian := by rw [hX0cd]; exact cd_isHermitian U _
  let X : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x => X0 + (x : ℂ) • X'
  have hXfun : expFam X0 X' = fun x => gibbs 1 (X x) := rfl
  have hXh : ∀ x, (X x).IsHermitian := by
    intro x
    show (X0 + (x : ℂ) • X').IsHermitian
    unfold Matrix.IsHermitian at hX0h hX' ⊢
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX0h, hX', Complex.star_def,
      Complex.conj_ofReal]
  have hent : ∀ i j, HasDerivAt (fun x : ℝ => X x i j) (X' i j) 0 := by
    intro i j
    have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (X' i j)).const_add (X0 i j)
    have h2 : (fun x : ℝ => X x i j) = fun x : ℝ => X0 i j + ((id x : ℝ) : ℂ) * X' i j := by
      funext x
      simp [X, Matrix.add_apply, Matrix.smul_apply]
    rw [h2]
    refine h1.congr_deriv ?_
    simp
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun x => X x i j) 0 :=
    fun i j => (hent i j).differentiableAt
  have hmd : matDeriv X 0 = X' := by
    ext i j
    unfold matDeriv
    rw [Matrix.of_apply]
    exact (hent i j).deriv
  have hg0 : gibbs 1 (X 0) = U * diagonal (fun i => (pv i : ℂ)) * Uᴴ := by
    have h0 : X 0 = X0 := by simp [X]
    have hev : ∀ j, Real.exp (-1 * -Real.log (pv j)) = pv j := fun j => by
      rw [show -1 * -Real.log (pv j) = Real.log (pv j) by ring, Real.exp_log (hpos j)]
    have hs : ∑ j, Real.exp (-1 * -Real.log (pv j)) = 1 := by
      simp only [hev]; exact hsum
    rw [h0, hX0cd, gibbs_cd hU 1 (fun i => -Real.log (pv i))]
    rw [hs]
    show cd U _ = cd U (fun i => (pv i : ℂ))
    congr 1
    funext i
    rw [div_one, hev i]
  rw [hXfun, qfi_gibbs_curve X 0 hXh hdiff U hU pv hg0, hmd]
  obtain ⟨N, hN⟩ : ∃ N, N = Uᴴ * X' * U := ⟨_, rfl⟩
  rw [← hN]
  have hNh : N.IsHermitian := by
    unfold Matrix.IsHermitian at hX' ⊢
    rw [hN, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX',
      Matrix.mul_assoc]
  have hN10 : ‖N 1 0‖ = ‖N 0 1‖ := by
    have h1 := congrFun (congrFun hNh 1) 0
    rw [Matrix.conjTranspose_apply] at h1
    rw [← h1, norm_star]
  have hN00 : ‖N 0 0‖ ^ 2 = (N 0 0).re ^ 2 := by
    conv_lhs => rw [herm_diag_real N hNh 0]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hN11 : ‖N 1 1‖ ^ 2 = (N 1 1).re ^ 2 := by
    conv_lhs => rw [herm_diag_real N hNh 1]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Fin.sum_univ_two, hpv0, hpv1]
  rw [hN10, hN00, hN11, Lfun_symm (1 - p) p]
  have hLpp : Lfun p p = p := by unfold Lfun; rw [if_pos rfl]
  have hL11 : Lfun (1 - p) (1 - p) = 1 - p := by unfold Lfun; rw [if_pos rfl]
  rw [hLpp, hL11]
  ring

end ChiAux

open PlanckThermal in
theorem solution (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : IsDensity ρ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hdiag : ρ = U * Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)] * Uᴴ) :
    let q : ℝ := if p = 1 / 2 then 1 / 4
      else (2 * p - 1) ^ 2 / (Real.log p - Real.log (1 - p)) ^ 2
    chiTildeRho ρ ^ 2 = (⨆ θ : ℝ, Real.cos θ ^ 2 * (p * (1 - p)) + Real.sin θ ^ 2 * q) ∧
    p * (1 - p) ≤ q ∧
    chiTildeRho ρ = (if p = 1 / 2 then 1 / 2
      else |2 * p - 1| / |Real.log p - Real.log (1 - p)|) := by
  intro q
  obtain ⟨pv, hpv⟩ : ∃ pv : Fin 2 → ℝ, pv = ![p, 1 - p] := ⟨_, rfl⟩
  have hpv0 : pv 0 = p := by rw [hpv]; rfl
  have hpv1 : pv 1 = 1 - p := by rw [hpv]; rfl
  have hpos : ∀ i, 0 < pv i := by
    intro i; fin_cases i
    · show 0 < pv 0; rw [hpv0]; exact hp0
    · show 0 < pv 1; rw [hpv1]; linarith
  have hsum : ∑ i, pv i = 1 := by rw [Fin.sum_univ_two, hpv0, hpv1]; ring
  have hρcd : ρ = ChiAux.cd U (fun i => ((pv i : ℝ) : ℂ)) := by
    rw [hdiag]
    unfold ChiAux.cd
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hpv]
  have hb : p * (1 - p) ≤ q := ChiAux.pq_le_q p hp0 hp1
  have hq0 : 0 ≤ q := le_trans (by nlinarith) hb
  have h1p : 0 < 1 - p := by linarith
  -- the coefficient of the transversal direction
  have hLq : Lfun p (1 - p) = 2 * q := by
    unfold Lfun
    show (if p = 1 - p then p else 2 * (p - (1 - p)) ^ 2 /
      ((Real.log p - Real.log (1 - p)) ^ 2 * (p + (1 - p)))) =
      2 * (if p = 1 / 2 then 1 / 4 else (2 * p - 1) ^ 2 / (Real.log p - Real.log (1 - p)) ^ 2)
    by_cases h : p = 1 / 2
    · have h' : p = 1 - p := by rw [h]; norm_num
      rw [if_pos h', if_pos h, h]; norm_num
    · have h' : ¬ p = 1 - p := by intro e; apply h; linarith
      rw [if_neg h', if_neg h]
      ring
  have hpt : pairTerm (pv 0) (pv 1) = q := by
    rw [hpv0, hpv1]
    unfold pairTerm
    show (if p = 1 - p then p / 2 else 1 / 4 * (4 * (p - (1 - p)) ^ 2 /
      ((Real.log p - Real.log (1 - p)) ^ 2 * (p + (1 - p))))) =
      (if p = 1 / 2 then 1 / 4 else (2 * p - 1) ^ 2 / (Real.log p - Real.log (1 - p)) ^ 2)
    by_cases h : p = 1 / 2
    · have h' : p = 1 - p := by rw [h]; norm_num
      rw [if_pos h', if_pos h, h]; norm_num
    · have h' : ¬ p = 1 - p := by intro e; apply h; linarith
      rw [if_neg h', if_neg h]
      ring
  -- every unit direction has Fisher information at most `q`
  have hup : ∀ X' : Matrix (Fin 2) (Fin 2) ℂ, X'.IsHermitian → specSeminorm X' = 1 →
      qfi (expFam (-(cfc Real.log (ChiAux.cd U (fun i => ((pv i : ℝ) : ℂ))))) X') 0 ≤ q := by
    intro X' hX' hsn
    have hq := ChiAux.qfi_qubit hU p hp0 hp1 X' hX'
    rw [← hpv] at hq
    rw [hq, hLq]
    have hNh : (Uᴴ * X' * U).IsHermitian := by
      unfold Matrix.IsHermitian at hX' ⊢
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX',
        Matrix.mul_assoc]
    have hs := ChiAux.qubit_seminorm_ge hU (Uᴴ * X' * U) hNh
    rw [ChiAux.conj_both hU X', hsn, one_pow] at hs
    have h4 : 0 ≤ ‖(Uᴴ * X' * U) 0 1‖ ^ 2 := sq_nonneg _
    have h5 : 0 ≤ (((Uᴴ * X' * U) 0 0).re - ((Uᴴ * X' * U) 1 1).re) ^ 2 := sq_nonneg _
    nlinarith
  -- the transversal direction attains `q`
  have hlow := ChiAux.chi_pairs hU pv hpos hsum {((0 : Fin 2), (1 : Fin 2))}
    (by intro x hx; rw [Finset.mem_singleton] at hx; rw [hx]; decide)
    (by intro x hx y hy hxy; rw [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy)
  rw [Finset.sum_singleton, hpt, ← hρcd] at hlow
  have hchi0 : 0 ≤ chiTildeRho ρ := by
    rw [hρcd]; exact ChiAux.chi_nonneg' hU pv hpos hsum
  have hchi : chiTildeRho ρ = Real.sqrt q := by
    apply le_antisymm
    · rw [hρcd]
      unfold chiTildeRho
      apply Real.sSup_le _ (Real.sqrt_nonneg _)
      rintro x ⟨X', hX', hsn, rfl⟩
      exact Real.sqrt_le_sqrt (hup X' hX' hsn)
    · calc Real.sqrt q ≤ Real.sqrt (chiTildeRho ρ ^ 2) := Real.sqrt_le_sqrt hlow
        _ = chiTildeRho ρ := Real.sqrt_sq hchi0
  have hchisq : chiTildeRho ρ ^ 2 = q := by rw [hchi, Real.sq_sqrt hq0]
  refine ⟨?_, hb, ?_⟩
  · rw [hchisq]
    have hbdd : BddAbove (Set.range fun θ : ℝ => Real.cos θ ^ 2 * (p * (1 - p)) + Real.sin θ ^ 2 * q) := by
      refine ⟨q, ?_⟩
      rintro y ⟨θ, rfl⟩
      have := Real.sin_sq_add_cos_sq θ
      have hc := sq_nonneg (Real.cos θ)
      nlinarith
    apply le_antisymm
    · refine le_ciSup_of_le hbdd (Real.pi / 2) ?_
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      ring_nf
      exact le_refl _
    · apply ciSup_le
      intro θ
      have := Real.sin_sq_add_cos_sq θ
      have hc := sq_nonneg (Real.cos θ)
      nlinarith
  · rw [hchi]
    show Real.sqrt (if p = 1 / 2 then 1 / 4
      else (2 * p - 1) ^ 2 / (Real.log p - Real.log (1 - p)) ^ 2) = _
    split_ifs with h
    · rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
