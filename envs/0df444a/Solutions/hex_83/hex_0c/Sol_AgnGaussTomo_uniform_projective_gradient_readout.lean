-- Prove2me | solution 1 for AgnGaussTomo.uniform_projective_gradient_readout
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:58:37.096069+00:00
-- url     : https://prove2.me/submissions/0f04556c-4aba-4cee-b46b-9b2a162bb0ef

import Mathlib
import Definitions.hex_ea.hex_0b.Def_AgnGaussTomo_IsSeededProjective
import Definitions.hex_63.hex_e9.Def_AgnGaussTomo_fobj
import Definitions.hex_5e.hex_05.Def_AgnGaussTomo_psi
import Theorems.hex_43.hex_3e.Thm_AgnGaussTomo_lemma_3_10
import Theorems.hex_df.hex_d2.Thm_AgnGaussTomo_lemma_3_11
import Theorems.hex_7d.hex_8e.Thm_BosonicLearn_fockPOVM_of_effect

/-!
# A bounded unbiased gradient measurement at every Bargmann center

At a parameter θ, take the complex span of ψ(θ) and its real tangent vectors.
A seeded Fourier measurement on an adapted orthonormal basis recovers the
off-reference density column. Differentiating the norm-one identity and
applying the adjoint differential yields the parameter gradient.
-/

section
open AgnGaussTomo MvPolynomial
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped NNReal ENNReal BigOperators

/-!
The polynomial embedding sends a Bargmann monomial coefficient to its Fock coefficient
by multiplying by the square root of the multi-index factorial. In these coordinates,
multiplication by the linear-plus-quadratic exponent is exactly the creation operator
`Kop`. The finite-photon estimate controls every polarized power of that exponent.
-/
namespace BargmannDerivatives
noncomputable section
private abbrev Occ (n : ℕ) := Occupation (Fin n)
private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) ℂ
private abbrev Fock (n : ℕ) := Hilbert (Occ n)

private def fac {n : ℕ} (u : Occ n) : ℝ := ∏ i, ((u i).factorial : ℝ)

private def coef {n : ℕ} (p : Pol n) (u : Occ n) : ℂ :=
  (Real.sqrt (fac u) : ℂ) * coeff (Finsupp.equivFunOnFinite.symm u) p

private lemma coef_mem {n : ℕ} (p : Pol n) : Memℓp (coef p) 2 := by
  classical
  apply Memℓp.of_exponent_ge (q := 0) _ (by norm_num)
  apply memℓp_zero
  apply (p.support.finite_toSet.image (fun a : Fin n →₀ ℕ => (⇑a : Occ n))).subset
  intro u hu
  refine ⟨Finsupp.equivFunOnFinite.symm u, ?_, rfl⟩
  apply MvPolynomial.mem_support_iff.mpr
  intro hc
  exact hu (by simp [coef,hc])

private def embed {n : ℕ} : Pol n →ₗ[ℝ] Fock n where
  toFun p := ⟨coef p, coef_mem p⟩
  map_add' p q := by ext u; change coef (p+q) u = coef p u + coef q u; simp [coef,mul_add]
  map_smul' r p := by
    ext u
    change coef (r • p) u = r • coef p u
    simp [coef,Complex.real_smul, mul_left_comm]

private lemma embed_apply {n : ℕ} (p : Pol n) (u : Occ n) : embed p u = coef p u := rfl

private lemma fac_lower {n : ℕ} (u : Occ n) (i : Fin n) (hu : 1 ≤ u i) :
    fac u = (u i : ℝ) * fac (Function.update u i (u i-1)) := by
  classical
  have h (j : Fin n) : ((Function.update u i (u i-1) j).factorial : ℝ) =
      Function.update (fun j => ((u j).factorial : ℝ)) i ((u i-1).factorial : ℝ) j := by
    by_cases hj : j=i <;> simp [hj]
  unfold fac
  simp_rw [h]
  rw [Finset.prod_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have e : (u i).factorial = u i * (u i-1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hu]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hu]
  push_cast [e]
  ring

private lemma embed_X {n : ℕ} (p : Pol n) (i : Fin n) (u : Occ n) :
    embed (X i * p) u = create i (embed p) u := by
  classical
  let a := Finsupp.equivFunOnFinite.symm u
  have he : i ∈ a.support ↔ 1 ≤ u i := by
    simp only [Finsupp.mem_support_iff]
    change u i ≠ 0 ↔ _
    omega
  change (Real.sqrt (fac u) : ℂ) * coeff a (X i*p) = _
  rw [coeff_X_mul']
  by_cases hu : 1 ≤ u i
  · rw [if_pos (he.mpr hu), create, if_pos hu]
    have hidx : a - Finsupp.single i 1 =
        Finsupp.equivFunOnFinite.symm (Function.update u i (u i-1)) := by
      ext j
      by_cases e : j=i <;> simp [a,e,Function.update_of_ne]
    rw [hidx, embed_apply, coef, fac_lower u i hu, Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast
    ring
  · simp [hu, create, he.not.mpr hu]

private def poly {n : ℕ} (θ : Pspace n) : Pol n :=
  ∑ i, C (θ.b i) * X i + C (1/2 : ℂ) * ∑ i, ∑ j, C (θ.A i j) * X i * X j

private lemma b_add {n : ℕ} (x y : Pspace n) (i : Fin n) :
    (x+y).b i = x.b i + y.b i := by simp [Pspace.b]; ring

private lemma A_add {n : ℕ} (x y : Pspace n) (i j : Fin n) :
    (x+y).A i j = x.A i j + y.A i j := by simp [Pspace.A]; ring

private lemma b_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i : Fin n) :
    (r • x).b i = (r : ℂ) * x.b i := by simp [Pspace.b]; ring

private lemma A_smul {n : ℕ} (r : ℝ) (x : Pspace n) (i j : Fin n) :
    (r • x).A i j = (r : ℂ) * x.A i j := by simp [Pspace.A]; ring

private def polyMap (n : ℕ) : Pspace n →ₗ[ℝ] Pol n where
  toFun := poly
  map_add' x y := by
    simp only [poly, b_add,A_add,map_add,add_mul, Finset.sum_add_distrib,mul_add]
    ring
  map_smul' r x := by
    change poly (r • x) = (r:ℝ) • poly x
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℝ ℂ (Pol n)]
    change poly (r • x) = C (r : ℂ) * poly x
    simp only [poly, b_smul, A_smul, map_mul, mul_assoc, ← Finset.mul_sum]
    ring

private lemma embed_Cmul {n : ℕ} (a : ℂ) (p : Pol n) (u : Occ n) :
    embed (C a * p) u = a * embed p u := by
  simp only [embed_apply, coef, coeff_C_mul]
  ring

private lemma embed_poly_mul {n : ℕ} (θ : Pspace n) (p : Pol n) :
    ⇑(embed (poly θ * p)) = Kop θ (embed p) := by
  funext u
  simp only [poly,add_mul, Finset.sum_mul, mul_assoc, map_add, map_sum, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, embed_Cmul, embed_X, Kop]
  have he (j : Fin n) : ⇑(embed (X j * p)) = create j (embed p) := funext (embed_X p j)
  simp_rw [he]

private def words (n k : ℕ) : MultilinearMap ℝ (fun _ : Fin k => Pspace n) (Fock n) :=
  embed.compMultilinearMap ((MultilinearMap.mkPiAlgebra ℝ (Fin k) (Pol n)).compLinearMap
    (fun _ => polyMap n))

@[simp] private lemma words_val {n k : ℕ} (h : Fin k → Pspace n) :
    words n k h = embed (∏ i, poly (h i)) := rfl

private lemma words_cons {n k : ℕ} (h : Fin (k+1) → Pspace n) :
    ⇑(words n (k+1) h) = Kop (h 0) (words n k (Fin.tail h)) := by
  rw [words_val, Fin.prod_univ_succ, embed_poly_mul, words_val]
  rfl

private lemma fock_norm_sq {n : ℕ} (f : Fock n) : ‖f‖ ^ 2 = ∑' u, ‖f u‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) f

private lemma fock_norm {n : ℕ} (f : Fock n) : ‖f‖ = Real.sqrt (∑' u, ‖f u‖ ^ 2) := by
  rw [← fock_norm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma embed_one {n : ℕ} (u : Occ n) :
    embed (1 : Pol n) u = if u = 0 then 1 else 0 := by
  classical
  have h : (Finsupp.equivFunOnFinite.symm u = 0) ↔ u = 0 := by
    constructor
    · intro he
      funext i
      exact DFunLike.congr_fun he i
    · rintro rfl
      ext i
      rfl
  by_cases he : u=0
  · subst u
    simp [embed_apply, coef, fac, h.mpr rfl]
  · simp [embed_apply, coef, coeff_one, he, Ne.symm (h.not.mpr he)]

private lemma create_ne {n : ℕ} (f : Occ n → ℂ) (i : Fin n) (u : Occ n) (h : create i f u ≠ 0) :
    ∃ v : Occ n, f v ≠ 0 ∧ (∑ j, u j) = (∑ j, v j) + 1 := by
  by_cases hi : 1 ≤ u i
  · refine ⟨Function.update u i (u i-1), ?_, ?_⟩
    · intro he
      exact h (by simp [create, hi, he])
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _), Finset.sdiff_singleton_eq_erase]
      have e := Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)
      omega
  · exact (h (by simp [create, hi])).elim

/-- A term of degree k in the parameters contains k to 2k photons. -/
private lemma word_band {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) (u : Occ n)
    (hu : words n k h u ≠ 0) : k ≤ ∑ j, u j ∧ ∑ j, u j ≤ 2*k := by
  classical
  induction k generalizing u with
  | zero =>
    have e : u=0 := by
      by_contra ne
      exact hu (by simp [words_val, embed_one, ne])
    simp [e]
  | succ k ih =>
    let f := words n k (Fin.tail h)
    have hrow : Kop (h 0) f u ≠ 0 := by
      rw [← words_cons] 
      exact hu
    by_cases hl : ∀ i, create i f u = 0
    · by_cases hq : ∀ i j, create i (create j f) u = 0
      · exact (hrow (by simp [Kop, hl, hq])).elim
      · push Not at hq
        obtain ⟨i,j,hij⟩ := hq
        obtain ⟨v,hv,ev⟩ := create_ne _ i u hij
        obtain ⟨w,hw,ew⟩ := create_ne _ j v hv
        have := ih (Fin.tail h) w hw
        omega
    · push Not at hl
      obtain ⟨i,hi⟩ := hl
      obtain ⟨v,hv,ev⟩ := create_ne _ i u hi
      have := ih (Fin.tail h) v hv
      omega

private lemma word_low {n k : ℕ} (h : Fin k → Pspace n) : LowPhoton (2*k) (words n k h) := by
  intro u hu
  by_contra hne
  exact (not_lt_of_ge (word_band k h u hne).2) hu

private lemma word_bound {n : ℕ} (k : ℕ) (h : Fin k → Pspace n) :
    ‖words n k h‖ ≤ 4^k * k.factorial * ∏ i, ‖h i‖ := by
  classical
  induction k with
  | zero =>
    rw [fock_norm]
    simp [words_val, embed_one, apply_ite]
  | succ k ih =>
    have hstep := AgnGaussTomo.lemma_3_10 n (h 0) (2*k) (words n k (Fin.tail h))
      (word_low (Fin.tail h))
    rw [← words_cons, ← fock_norm, ← fock_norm] at hstep
    calc
      _ ≤ _ := hstep
      _ ≤ 2*((2*k:ℕ)+2 : ℝ)*‖h 0‖*(4^k * k.factorial * ∏ i, ‖Fin.tail h i‖) := by
        gcongr
        exact ih _
      _ = _ := by rw [Nat.factorial_succ, Fin.prod_univ_succ, pow_succ]; push_cast; dsimp [Fin.tail]; ring

/-- Multilinear Taylor coefficients of the unnormalized Fock vector. -/
noncomputable def rawSeries (n : ℕ) : FormalMultilinearSeries ℝ (Pspace n) (Fock n) :=
  fun k => ((k.factorial : ℝ)⁻¹) •
    (words n k).mkContinuous (4^k * k.factorial) (word_bound k)

theorem rawSeries_bound (n k : ℕ) : ‖rawSeries n k‖ ≤ 4^k := by
  rw [rawSeries, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (k.factorial : ℝ)⁻¹ * (4^k * k.factorial) := by
      gcongr
      apply MultilinearMap.mkContinuous_norm_le
      positivity
    _ = _ := by field_simp

private lemma raw_radius (n : ℕ) : (↑(1/4 : ℝ≥0) : ℝ≥0∞) ≤ (rawSeries n).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro k
  calc
    _ ≤ (4:ℝ)^k * ((1/4 : ℝ≥0):ℝ)^k := by gcongr; exact rawSeries_bound n k
    _ = _ := by rw [← mul_pow]; norm_num

private lemma inside {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    x ∈ Metric.eball (0 : Pspace n) (rawSeries n).radius := by
  apply lt_of_lt_of_le _ (raw_radius n)
  rw [edist_dist, dist_zero_right]
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _)]
  exact_mod_cast hx

private def raw {n : ℕ} (x : Pspace n) : Fock n := (rawSeries n).sum x

private lemma raw_coords {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) (u : Occ n) :
    raw x u = Phi x u := by
  classical
  have h := (rawSeries n).hasSum (inside x hx)
  have e := (lp.evalCLM ℝ (fun _ : Occ n => ℂ) 2 u).hasSum h
  change HasSum (fun k => rawSeries n k (fun _ => x) u) (raw x u) at e
  rw [← e.tsum_eq, tsum_eq_sum (s := Finset.range (∑ i, u i + 1))]
  · unfold Phi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change ((k.factorial : ℝ)⁻¹) • (embed (∏ _ : Fin k, poly x) u) = _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, embed_apply, coef,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, fac, poly]
    ring
  · intro k hk
    have hlt : (∑ i, u i) < k := by simpa [Finset.mem_range] using hk
    have hw : words n k (fun _ => x) u = 0 := by
      by_contra hne
      exact (not_lt_of_ge (word_band k _ u hne).1) hlt
    change (k.factorial : ℝ)⁻¹ • (words n k (fun _ => x) u) = 0
    rw [hw, smul_zero]

private lemma raw_ne {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : raw x ≠ 0 := by
  intro he
  have h := raw_coords x hx 0
  rw [he] at h
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  simp [Phi, h0] at h

private lemma raw_analytic {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    AnalyticAt ℝ raw x :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).analyticAt_of_mem
    (inside x hx)

private lemma psi_normalized {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) :
    psi x = ‖raw x‖⁻¹ • raw x := by
  classical
  let v := raw x
  have hsq : (∑' u, ‖Phi x u‖^2) = ‖v‖^2 := by simp_rw [← raw_coords x hx]; exact (fock_norm_sq _).symm
  have hscale : (∑' u, ‖Phi x u‖ ^ 2) ^ (-(1/2 : ℝ)) = ‖v‖⁻¹ := by
    rw [hsq,Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  have eqc : (fun u => ((‖v‖⁻¹ : ℝ) : ℂ) * Phi x u) = ⇑(‖v‖⁻¹ • v) := by
    funext u
    rw [← raw_coords x hx]
    rfl
  let w : Occ n → ℂ := fun u => (((∑' z, ‖Phi x z‖^2)^(-(1/2 : ℝ)) : ℝ) : ℂ) * Phi x u
  have hw : w = ⇑(‖v‖⁻¹ • v) := by simpa only [w, hscale] using eqc
  have hm : Memℓp w 2 := hw ▸ lp.memℓp _
  change (if h : Memℓp w 2 then ⟨w, h⟩ else 0 : Fock n) = _
  rw [dif_pos hm]
  exact Subtype.ext hw

/-- The normalized vectors have unit Fock norm near the vacuum. -/
theorem psi_norm_near {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1 / 4) : ‖psi x‖ = 1 := by
  rw [psi_normalized x hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (raw_ne x hx))]

private lemma at_zero (n : ℕ) : HasFPowerSeriesAt raw (rawSeries n) 0 :=
  ((rawSeries n).hasFPowerSeriesOnBall (lt_of_lt_of_le (by norm_num) (raw_radius n))).hasFPowerSeriesAt

private lemma raw_zero (n : ℕ) : raw (0 : Pspace n) = lp.single 2 0 1 := by
  rw [← (at_zero n).coeff_zero (fun _ => 0)]
  ext u
  change ((((0:ℕ).factorial : ℝ)⁻¹) • words n 0 (fun _ => 0)) u = _
  rw [show (↑(0:ℕ).factorial : ℝ) = 1 by norm_num, inv_one, one_smul, words_val]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, embed_one]
  by_cases hu : u = 0 <;> simp [hu, lp.single_apply]

theorem psi_zero (n : ℕ) : psi (0 : Pspace n) = lp.single 2 0 1 := by
  rw [psi_normalized _ (by norm_num), raw_zero]
  simp

private lemma raw_norm_lower {n : ℕ} (x : Pspace n) (hx : ‖x‖ < 1/4) : 1 ≤ ‖raw x‖ := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; rfl
  have hc := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞) ≠ 0) (raw x) 0
  simpa [raw_coords x hx, Phi, h0] using hc

private lemma fderiv_psi_zero (n : ℕ) :
    fderiv ℝ (psi (n := n)) 0 = fderiv ℝ (raw (n := n)) 0 := by
  let c (x : Pspace n) := ‖raw x‖⁻¹
  have hnorm : ‖raw (0 : Pspace n)‖ = 1 := by rw [raw_zero]; simp
  have hr := (at_zero n).differentiableAt
  have hc : DifferentiableAt ℝ c 0 := (hr.norm ℂ (raw_ne _ (by norm_num))).inv (by simp [hnorm])
  have he : psi (n:=n) =ᶠ[nhds 0] (fun y => c y • raw y) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by norm_num : ‖(0 : Pspace n)‖ < (1:ℝ)/4)] with y hy
    exact psi_normalized y hy
  have hm : IsLocalMax c 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by norm_num : ‖(0 : Pspace n)‖ < (1:ℝ)/4)] with y hy
    change ‖raw y‖⁻¹ ≤ ‖raw (0 : Pspace n)‖⁻¹
    rw [hnorm, inv_one]
    exact inv_le_one_of_one_le₀ (raw_norm_lower y hy)
  rw [he.fderiv_eq]
  change fderiv ℝ (c • (raw : Pspace n → Fock n)) 0 = _
  rw [fderiv_smul hc hr, hm.fderiv_eq_zero]
  simp [c, hnorm]

/-- The vacuum tangent is created by the linear-plus-quadratic creation operator. -/
theorem fderiv_psi_zero_apply {n : ℕ} (h : Pspace n) (u : Occ n) :
    fderiv ℝ (psi (n:=n)) 0 h u = Kop h (lp.single 2 (0 : Occ n) 1 : Fock n) u := by
  rw [fderiv_psi_zero, (at_zero n).fderiv_eq]
  change ((((1:ℕ).factorial : ℝ)⁻¹) • words n 1 (fun _ => h)) u = _
  rw [show (↑(1:ℕ).factorial : ℝ) = 1 by norm_num, inv_one, one_smul, words_val]
  rw [Fin.prod_univ_one]
  have he : embed (1 : Pol n) = (lp.single 2 0 1 : Fock n) := by
    ext i
    rw [embed_one]
    by_cases hi : i = 0 <;> simp [hi, lp.single_apply]
  rw [← he, ← embed_poly_mul]
  simp

end
end BargmannDerivatives

open AgnGaussTomo
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal ComplexOrder BigOperators
namespace NearVacuumGeometry
noncomputable section
/-- The bounded operator of a nuclear expansion. -/
private def nuclearOp {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, InnerProductSpace.rankOne ℂ (e.left k) (e.right k)

private lemma nuclear_summable {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    Summable (fun k => ‖InnerProductSpace.rankOne ℂ (e.left k) (e.right k)‖) := by
  simpa using e.summable

private lemma basis_coeff {I : Type} [DecidableEq I] {X : Matrix I I ℂ}
    (e : NuclearExpansion X) (i j : I) :
    nuclearOp e (lp.single 2 j (1 : ℂ)) i = X i j := by
  let T := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp
    (ContinuousLinearMap.apply ℂ (Hilbert I) (lp.single 2 j (1 : ℂ) : Hilbert I))
  have h := T.map_tsum (nuclear_summable e).of_norm
  change nuclearOp e (lp.single 2 j (1:ℂ)) i =
    ∑' k, (InnerProductSpace.rankOne ℂ (e.left k) (e.right k) (lp.single 2 j (1:ℂ))) i at h
  rw [h, e.coefficients]
  apply tsum_congr
  intro k
  simp [lp.inner_single_right, RCLike.inner_apply, mul_comm]

private lemma rows_of_basis {I : Type} [DecidableEq I] {X : Matrix I I ℂ}
    (F : Hilbert I →L[ℂ] Hilbert I) (mat : ∀ i j, F (lp.single 2 j 1) i = X i j)
    (v : Hilbert I) (i : I) : HasSum (fun j => X i j * v j) (F v i) := by
  let T := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp F
  have h := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v).mapL T
  suffices he : (fun j => X i j * v j) = (fun j => T (lp.single 2 j (v j))) by
    rw [he]
    exact h
  funext j
  have hs : lp.single 2 j (v j) = (v j) • (lp.single 2 j 1 : Hilbert I) := by
    rw [← lp.single_smul]; simp
  simp only [hs, T, ContinuousLinearMap.comp_apply, map_smul]
  change X i j * v j = v j * F (lp.single 2 j 1) i
  rw [mat, mul_comm]

/-- The density operator associated with its coefficients in the Fock basis. -/
def stateOp {I : Type} (ρ : State I) : Hilbert I →L[ℂ] Hilbert I :=
  nuclearOp ρ.density.1.some

theorem stateOp_rows {I : Type} [DecidableEq I] (ρ : State I) (v : Hilbert I) (i : I) :
    HasSum (fun j => ρ.coefficients i j * v j) (stateOp ρ v i) :=
  rows_of_basis _ (basis_coeff _) _ _

theorem fobj_eq_inner {n : ℕ} (ρ : State (Occupation (Fin n))) (θ : Pspace n) :
    fobj ρ.coefficients θ = 1 - (inner ℂ (psi θ) (stateOp ρ (psi θ))).re := by
  rw [fobj, lp.inner_eq_tsum]
  congr 2
  apply tsum_congr
  intro i
  have h := (stateOp_rows ρ (psi θ) i).mul_left (star ((psi θ) i))
  simpa [RCLike.inner_apply,mul_assoc,mul_comm,mul_left_comm] using h.tsum_eq



theorem stateOp_symmetric {I : Type} [DecidableEq I] (ρ : State I) :
    (stateOp ρ).toLinearMap.IsSymmetric := by
  classical
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro v
  have hc : IsClosed {w : Hilbert I | (inner ℂ w (stateOp ρ w)).im = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hr : (inner ℂ v (stateOp ρ v)).im = 0 := by
    apply hc.mem_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
    apply Filter.Eventually.of_forall
    intro s
    change (inner ℂ (∑ i ∈ s, lp.single 2 i (v i))
      (stateOp ρ (∑ i ∈ s, lp.single 2 i (v i)))).im = 0
    have hs (i : I) : lp.single 2 i (v i) = (v i) • (lp.single 2 i 1 : Hilbert I) := by
      rw [← lp.single_smul]; simp
    have he (i j : I) : inner ℂ (lp.single 2 i (v i) : Hilbert I)
        (stateOp ρ (lp.single 2 j (v j))) = star (v i) * ρ.coefficients i j * v j := by
      rw [hs j, map_smul, inner_smul_right, lp.inner_single_left]
      change v j * (stateOp ρ (lp.single 2 j 1) i * star (v i)) = _
      rw [show stateOp ρ (lp.single 2 j 1) i = _ from basis_coeff _ i j]
      ring
    simp_rw [map_sum, sum_inner, inner_sum, he]
    exact (ρ.density.2.1 s v).1
  change (starRingEnd ℂ) (inner ℂ (stateOp ρ v) v) = inner ℂ (stateOp ρ v) v
  rw [← inner_conj_symm (stateOp ρ v) v, Complex.conj_conj, Complex.conj_eq_iff_im.mpr hr]


private lemma psi_differentiable {n : ℕ} (θ : Pspace n) (hθ : ‖θ‖ ≤ 1/8) :
    DifferentiableAt ℝ psi θ := by
  obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
  exact ((h n 1 (by decide) θ hθ).1).differentiableAt (by norm_num)

theorem contDiffAt_fobj {n : ℕ} (ρ : State (Occupation (Fin n))) (θ : Pspace n)
    (hθ : ‖θ‖ ≤ 1/8) (k : ℕ) : ContDiffAt ℝ k (fobj ρ.coefficients) θ := by
  obtain ⟨_,h⟩ := AgnGaussTomo.lemma_3_11
  have hp : ContDiffAt ℝ k psi θ := ((h n (k+1) (by omega) θ hθ).1).of_le (by norm_cast; omega)
  rw [show fobj ρ.coefficients = _ from funext (fobj_eq_inner ρ)]
  apply contDiffAt_const.sub
  exact Complex.reCLM.contDiff.contDiffAt.comp θ (hp.inner ℂ (((stateOp ρ).restrictScalars ℝ).contDiff.contDiffAt.comp θ hp))

theorem fderiv_fobj_apply {n : ℕ} (ρ : State (Occupation (Fin n))) (θ h : Pspace n)
    (hθ : ‖θ‖ ≤ 1/8) : fderiv ℝ (fobj ρ.coefficients) θ h =
      -2 * (inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re := by
  let F := (stateOp ρ).restrictScalars ℝ
  have hp := (psi_differentiable θ hθ).hasFDerivAt
  have hin := hp.inner ℂ (F.hasFDerivAt.comp θ hp)
  have hh := (hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) θ).sub (Complex.reCLM.hasFDerivAt.comp θ hin)
  rw [show fobj ρ.coefficients = _ from funext (fobj_eq_inner ρ)]
  change HasFDerivAt (fun x => 1 - (inner ℂ (psi x) (stateOp ρ (psi x))).re) _ θ at hh
  rw [hh.fderiv]
  change 0 - (inner ℂ (psi θ) (stateOp ρ (fderiv ℝ psi θ h)) +
    inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re = _
  have he := stateOp_symmetric ρ (psi θ) (fderiv ℝ psi θ h)
  change inner ℂ (stateOp ρ (psi θ)) (fderiv ℝ psi θ h) =
    inner ℂ (psi θ) (stateOp ρ (fderiv ℝ psi θ h)) at he
  have hr : (inner ℂ (stateOp ρ (psi θ)) (fderiv ℝ psi θ h)).re =
      (inner ℂ (fderiv ℝ psi θ h) (stateOp ρ (psi θ))).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [← he, Complex.add_re, hr]
  ring


theorem fderiv_fobj_vacuum {n : ℕ} (ρ : State (Occupation (Fin n))) (h : Pspace n) :
    fderiv ℝ (fobj ρ.coefficients) 0 h =
      -2 * (inner ℂ (fderiv ℝ psi 0 h) (stateOp ρ (lp.single 2 0 1))).re := by
  simpa only [BargmannDerivatives.psi_zero] using fderiv_fobj_apply ρ 0 h (by norm_num)


end
end NearVacuumGeometry

end

section
open scoped BigOperators ComplexConjugate
open Finset

namespace AgnGaussTomo.FourierGradient

/-- The four recorded classical phases in the vacuum interference measurement. -/
noncomputable def phase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private lemma phase_unit (s : Fin 4) : phase s * conj (phase s) = 1 := by
  fin_cases s <;> simp [phase]

private lemma phase_norm (s : Fin 4) : ‖phase s‖ = 1 := by
  fin_cases s <;> simp [phase]

variable {D : ℕ} [NeZero D]

/-- The unnormalized Fourier columns, with the distinguished row carrying the seed. -/
noncomputable def entry (s : Fin 4) (k i : ZMod D) : ℂ :=
  if i = 0 then phase s else ZMod.stdAddChar (i * k)

/-- The unnormalized coefficient recorded in nonvacuum row i. -/
noncomputable def record (s : Fin 4) (k i : ZMod D) : ℂ :=
  if i = 0 then 0 else conj (phase s) * ZMod.stdAddChar (i * k)

/-- One normalized rank-one effect in the low-photon subspace. -/
noncomputable def proj (s : Fin 4) (k : ZMod D) : Matrix (ZMod D) (ZMod D) ℂ :=
  fun i j => (D : ℂ)⁻¹ * entry s k i * conj (entry s k j)

private lemma fourier_orthogonal (i j : ZMod D) :
    ∑ k : ZMod D, ZMod.stdAddChar (i*k) * conj (ZMod.stdAddChar (j*k)) =
      if i = j then (D : ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul]
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D (sub_ne_zero.mpr h))

private lemma char_unit (t : ZMod D) : ZMod.stdAddChar t * conj (ZMod.stdAddChar t) = 1 := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

private lemma entry_unit (s : Fin 4) (k i : ZMod D) :
    entry s k i * conj (entry s k i) = 1 := by
  by_cases hi : i = 0
  · simp [entry, hi, phase_unit]
  · simp [entry, hi, char_unit]

private lemma entry_as_row (s : Fin 4) (k i : ZMod D) :
    entry s k i = (if i = 0 then phase s else 1) * ZMod.stdAddChar (i*k) := by
  by_cases hi : i = 0 <;> simp [entry, hi]

theorem hermitian (s : Fin 4) (k i j : ZMod D) :
    proj s k i j = conj (proj s k j i) := by
  simp [proj, mul_comm, mul_assoc]

theorem idempotent (s : Fin 4) (k i j : ZMod D) :
    ∑ l, proj s k i l * proj s k l j = proj s k i j := by
  have h (l : ZMod D) : proj s k i l * proj s k l j = (D : ℂ)⁻¹ * proj s k i j := by
    unfold proj
    linear_combination (D : ℂ)⁻¹^2 * entry s k i * conj (entry s k j) * (entry_unit s k l)
  simp only [h, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast NeZero.ne D), one_mul]

theorem complete (s : Fin 4) (i j : ZMod D) :
    ∑ k, proj s k i j = (1 : Matrix (ZMod D) (ZMod D) ℂ) i j := by
  let m (t : ZMod D) : ℂ := if t = 0 then phase s else 1
  have h (k : ZMod D) : proj s k i j = ((D : ℂ)⁻¹ * m i * conj (m j)) *
      (ZMod.stdAddChar (i*k) * conj (ZMod.stdAddChar (j*k))) := by
    simp only [proj, entry_as_row, map_mul, m]
    ring
  simp_rw [h]
  rw [← mul_sum, fourier_orthogonal, Matrix.one_apply]
  split_ifs with hij
  · subst j
    have hu : m i * conj (m i) = 1 := by
      by_cases hi : i = 0 <;> simp [m, hi, phase_unit]
    rw [mul_assoc ((D : ℂ)⁻¹), hu, mul_one, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne D)]
  · simp

private lemma mean_phase_char (i j l : ZMod D) (k : ZMod D) (hl : l ≠ 0) :
    ∑ s : Fin 4, record s k l * entry s k i * conj (entry s k j) =
      if i = 0 ∧ j ≠ 0 then
        4 * (ZMod.stdAddChar (l*k) * conj (ZMod.stdAddChar (j*k))) else 0 := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  all_goals simp [record, entry, hl, hi, hj, phase, Fin.sum_univ_four]
  all_goals apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- Averaging the recorded complex coefficient against the Born probability of the
four-phase Fourier projectors recovers exactly the specified nonvacuum matrix entry. -/
theorem unbiased (A : Matrix (ZMod D) (ZMod D) ℂ) (l : ZMod D) (hl : l ≠ 0) :
    ∑ s : Fin 4, ∑ k : ZMod D, record s k l *
        ((1/4:ℂ) * ∑ i, ∑ j, proj s k i j * A j i) = A l 0 := by
  let f (s : Fin 4) (k i j : ZMod D) :=
    record s k l * entry s k i * conj (entry s k j)
  have hex (s : Fin 4) (k : ZMod D) :
      record s k l * ((1/4:ℂ) * ∑ i, ∑ j, proj s k i j * A j i) =
        ∑ i, ∑ j, ((1/4:ℂ) * (D:ℂ)⁻¹ * A j i) * f s k i j := by
    simp_rw [← mul_assoc, mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    dsimp only [proj, f]
    ring
  let a i j := (1/4:ℂ) * (D:ℂ)⁻¹ * A j i
  have hf (i j : ZMod D) :
      ∑ s : Fin 4, ∑ k, a i j * f s k i j =
        if i = 0 ∧ l = j then A j i else 0 := by
    rw [sum_comm]
    simp_rw [← mul_sum, f, mean_phase_char _ _ l _ hl]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi,hj,hl]
    · simp only [hi, true_and, if_pos hj]
      rw [← mul_sum, fourier_orthogonal]
      simp only [mul_ite, mul_zero]
      dsimp [a]
      split_ifs
      · field_simp [show (D : ℂ) ≠ 0 by exact_mod_cast NeZero.ne D]
      · rfl
    · simp [hi]
    · simp [hi]
  let G (s : Fin 4) (k i j : ZMod D) := a i j * f s k i j
  have swap (H : Fin 4 → ZMod D → ZMod D → ZMod D → ℂ) :
      ∑ s, ∑ k, ∑ i, ∑ j, H s k i j = ∑ i, ∑ j, ∑ s, ∑ k, H s k i j := by
    simp_rw [sum_comm (f := fun k i : ZMod D => ∑ j, H _ k i j)]
    rw [sum_comm]
    simp_rw [sum_comm (f := fun k j : ZMod D => H _ k _ j),
      sum_comm (f := fun (s : Fin 4) (j : ZMod D) => ∑ k, H s k _ j)]
  simp_rw [hex]
  change ∑ s, ∑ k, ∑ i, ∑ j, G s k i j = _
  rw [swap]
  simp_rw [G,hf]
  simp [ite_and]

end AgnGaussTomo.FourierGradient

end

section
open MeasureTheory BosonicLearn
open scoped BigOperators ComplexConjugate

namespace AgnGaussTomo.FourierGradient
noncomputable section

variable {I O : Type} [DecidableEq I]

/-- The finite vector quadratic form, linear in its matrix argument. -/
def testForm (t : Finset I) (z : I → ℂ) : Matrix I I ℂ →ₗ[ℂ] ℂ where
  toFun A := ∑ i ∈ t, ∑ j ∈ t, star (z i) * A i j * z j
  map_add' A B := by simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

lemma testForm_one (t : Finset I) (z : I → ℂ) :
    testForm t z 1 = ((∑ i ∈ t, ‖z i‖^2 : ℝ) : ℂ) := by
  classical
  change ∑ i ∈ t, ∑ j ∈ t, _ = _
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · simp [Complex.mul_conj', mul_comm]
  · intro j _ hj
    simp [hj.symm]
  · simp [hi]

/-- A finite list of positive matrix effects adding to the identity extends
to a POVM on the discrete outcome space. -/
theorem atomicPOVM [Fintype O] [MeasurableSpace O]
    (A : O → Matrix I I ℂ) (hA : ∀ o t z, (testForm t z (A o)).im = 0 ∧
      0 ≤ (testForm t z (A o)).re) (hsum : ∑ o, A o = 1) :
    ∃ P : FockPOVM I O, ∀ o, P.effect {o} = A o := by
  classical
  let eff (B : Set O) : Matrix I I ℂ := ∑ o, if o ∈ B then A o else 0
  have hu : eff Set.univ = 1 := by simpa [eff] using hsum
  have hsplit (B : Set O) : eff B + eff Bᶜ = 1 := by
    rw [← hsum]
    dsimp only [eff]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : o ∈ B <;> simp [ho]
  have hf (B : Set O) (t : Finset I) (z : I → ℂ) :
      (testForm t z (eff B)).im = 0 ∧ 0 ≤ (testForm t z (eff B)).re := by
    simp only [eff, map_sum, apply_ite, map_zero, Complex.im_sum, Complex.re_sum]
    constructor
    · apply Finset.sum_eq_zero
      intro o _
      split_ifs <;> simp [hA]
    · apply Finset.sum_nonneg
      intro o _
      split_ifs <;> simp [hA]
  obtain ⟨P,hP⟩ := fockPOVM_of_effect eff (fun B _ t z => by
    refine ⟨(hf B t z).1, (hf B t z).2, ?_⟩
    have he := congrArg (fun A => (testForm t z A).re) (hsplit B)
    simp only [map_add, Complex.add_re, testForm_one, Complex.ofReal_re] at he
    change (testForm t z (eff B)).re ≤ _
    linarith [(hf Bᶜ t z).2]) hu (by
      intro i j B _ hdis
      have h (o : O) : HasSum (fun n : ℕ => if o ∈ B n then A o i j else 0)
          (if o ∈ ⋃ n, B n then A o i j else 0) := by
        by_cases ho : ∃ n, o ∈ B n
        · obtain ⟨m,hm⟩ := ho
          have hex : o ∈ ⋃ n, B n := Set.mem_iUnion.mpr ⟨m,hm⟩
          simp only [if_pos hex]
          convert hasSum_single (f := fun n => if o ∈ B n then A o i j else 0) m ?_ using 1
          · simp [hm]
          · intro n hn
            have : o ∉ B n := fun h => Set.disjoint_left.mp (hdis hn) h hm
            simp [this]
        · have hh : ∀ n, o ∉ B n := not_exists.mp ho
          simp [hh, hasSum_zero]
      have happ (C : Set O) : eff C i j = ∑ o, if o ∈ C then A o i j else 0 := by
        dsimp only [eff]
        rw [Matrix.sum_apply]
        apply Finset.sum_congr rfl
        intro o _
        split_ifs <;> rfl
      simp_rw [happ]
      exact hasSum_sum (s := (Finset.univ : Finset O)) (fun o _ => h o))
  use P
  intro o
  rw [hP]
  simp [eff]

end
end AgnGaussTomo.FourierGradient

end

section
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder
open Finset MeasureTheory BosonicLearn
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open AgnGaussTomo.FourierGradient

namespace AgnGaussTomo.ProjectiveBasis
noncomputable section

variable {I : Type} [DecidableEq I]

private def basis (i : I) : Hilbert I := lp.single 2 i 1
def opArray (T : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ := fun i j => T (basis j) i

private lemma single_eq (i : I) (z : ℂ) : lp.single 2 i z = z • (basis i : Hilbert I) := by
  rw [basis, ← lp.single_smul]; simp

lemma array_rows (T : Hilbert I →L[ℂ] Hilbert I) (v : Hilbert I) (i : I) :
    HasSum (fun j => opArray T i j * v j) (T v i) := by
  let L := (lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).comp T
  have h := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v).mapL L
  suffices e : (fun j => opArray T i j * v j) = (fun j => L (lp.single 2 j (v j))) by
    rw [e]
    exact h
  funext j
  rw [single_eq, map_smul]
  change T (basis j) i * v j = v j * T (basis j) i
  ring

lemma array_hermitian (T : Hilbert I →L[ℂ] Hilbert I) (hT : T.IsSymmetric) (i j : I) :
    opArray T i j = star (opArray T j i) := by
  have h := hT (basis i) (basis j)
  change inner ℂ (T (basis i)) (basis j) = inner ℂ (basis i) (T (basis j)) at h
  simpa [opArray,basis,lp.inner_single_left,lp.inner_single_right,RCLike.inner_apply] using h.symm

lemma array_square (T : Hilbert I →L[ℂ] Hilbert I) (hT : IsIdempotentElem T) (i j : I) :
    ∑' l, opArray T i l * opArray T l j = opArray T i j := by
  have h := (array_rows T (T (basis j)) i).tsum_eq
  change T*T=T at hT
  have he := congrArg (fun (B : Hilbert I →L[ℂ] Hilbert I) => B (basis j) i) hT
  exact h.trans he

lemma array_testForm (T : Hilbert I →L[ℂ] Hilbert I) (t : Finset I) (z : I → ℂ) :
    testForm t z (opArray T) = inner ℂ (∑ i ∈ t, lp.single 2 i (z i) : Hilbert I)
        (T (∑ i ∈ t, lp.single 2 i (z i))) := by
  change ∑ i ∈ t, ∑ j ∈ t, _ = _
  simp_rw [map_sum, sum_inner, inner_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [single_eq j, map_smul, inner_smul_right, lp.inner_single_left]
  change star (z i) * opArray T i j * z j = z j * (T (basis j) i * star (z i))
  dsimp only [opArray]
  ring

lemma array_pos (T : Hilbert I →L[ℂ] Hilbert I) (hT : T.IsSymmetric) (hid : IsIdempotentElem T)
    (t : Finset I) (z : I → ℂ) :
    (testForm t z (opArray T)).im = 0 ∧ 0 ≤ (testForm t z (opArray T)).re := by
  rw [array_testForm]
  let v : Hilbert I := ∑ i ∈ t, lp.single 2 i (z i)
  change (inner ℂ v (T v)).im = 0 ∧ 0 ≤ (inner ℂ v (T v)).re
  have he : T (T v) = T v := congrArg (fun (B : Hilbert I →L[ℂ] Hilbert I) => B v) hid.eq
  have h := hT v (T v)
  change inner ℂ (T v) (T v) = inner ℂ v (T (T v)) at h
  rw [he] at h
  rw [←h,inner_self_eq_norm_sq_to_K]
  change (((‖T v‖:ℂ)^2).im=0) ∧ 0 ≤ ((‖T v‖:ℂ)^2).re
  rw [← Complex.ofReal_pow]
  exact ⟨rfl,sq_nonneg _⟩

lemma array_one : opArray (1 : Hilbert I →L[ℂ] Hilbert I) = 1 := by
  ext i j
  by_cases h : i=j <;> simp [opArray,basis,Matrix.one_apply,h,lp.single_apply,h]

lemma array_sum {K : Type*} [Fintype K] (A : K → Hilbert I →L[ℂ] Hilbert I) :
    ∑ k, opArray (A k) = opArray (∑ k, A k) := by
  ext i j
  change (∑ k, opArray (A k)) i j = (∑ k, A k) (basis j) i
  rw [Matrix.sum_apply, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  rfl

/-- Real positivity of a general Fock-state quadratic form follows by taking limits of
finite-supported test vectors. -/
lemma stateOp_quadratic_nonneg (ρ : State I) (v : Hilbert I) :
    0 ≤ (inner ℂ v (NearVacuumGeometry.stateOp ρ v)).re := by
  classical
  let T := NearVacuumGeometry.stateOp ρ
  have hc : IsClosed {w : Hilbert I | 0 ≤ (inner ℂ w (T w)).re} := isClosed_le continuous_const (by fun_prop)
  apply hc.mem_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) v)
  apply Filter.Eventually.of_forall
  intro s
  change 0 ≤ (inner ℂ (∑ i ∈ s, lp.single 2 i (v i) : Hilbert I) (T _)).re
  rw [← array_testForm]
  have hb : opArray T = ρ.coefficients := by
    ext i j
    have h := (NearVacuumGeometry.stateOp_rows ρ (basis j) i).tsum_eq
    rw [tsum_eq_single j (by intro j' hj; rw [basis,lp.single_apply_ne _ _ _ hj, mul_zero])] at h
    simpa [opArray,basis,T] using h.symm
  rw [hb]
  exact (ρ.density.2.1 s v).2

lemma stateOp_mat (ρ : State I) : opArray (NearVacuumGeometry.stateOp ρ) = ρ.coefficients := by
  ext i j
  have h := (NearVacuumGeometry.stateOp_rows ρ (basis j) i).tsum_eq
  rw [tsum_eq_single j (by intro j' hj; rw [basis,lp.single_apply_ne _ _ _ hj, mul_zero])] at h
  simpa [opArray,basis] using h.symm

/-- The trace of an unnormalized rank-one effect against a density matrix. -/
lemma rankOne_trace (ρ : State I) (v : Hilbert I) :
    (∑' i, ∑' j, opArray (InnerProductSpace.rankOne ℂ v v) i j * ρ.coefficients j i) =
      inner ℂ v (NearVacuumGeometry.stateOp ρ v) := by
  let T := NearVacuumGeometry.stateOp ρ
  have hherm (i j : I) : ρ.coefficients j i = star (ρ.coefficients i j) := by
    rw [← stateOp_mat ρ]
    exact array_hermitian T (NearVacuumGeometry.stateOp_symmetric ρ) j i
  have hrow (i : I) : ∑' j, opArray (InnerProductSpace.rankOne ℂ v v) i j * ρ.coefficients j i =
      v i * conj (T v i) := by
    have h := (Complex.hasSum_conj'.mpr (NearVacuumGeometry.stateOp_rows ρ v i)).mul_left (v i)
    rw [← h.tsum_eq]
    apply tsum_congr
    intro j
    rw [hherm, map_mul]
    simp [opArray, basis, lp.inner_single_right, RCLike.inner_apply, Complex.star_def, mul_comm, mul_left_comm, mul_assoc]
  have hsym := NearVacuumGeometry.stateOp_symmetric ρ v v
  change inner ℂ (T v) v = inner ℂ v (T v) at hsym
  rw [← hsym, lp.inner_eq_tsum]
  exact tsum_congr hrow

end
end AgnGaussTomo.ProjectiveBasis

end

section
open Finset
open scoped BigOperators ComplexConjugate
open AgnGaussTomo.FourierGradient
namespace AgnGaussTomo.ProjectiveBasis
noncomputable section

variable {D : ℕ} [NeZero D]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Synthesis in a finite family. -/
def synthesise (v : ZMod D → H) (u : ZMod D → ℂ) : H := ∑ i, u i • v i

lemma synth_inner (v : ZMod D → H) (hv : Orthonormal ℂ v) (x y : ZMod D → ℂ) :
    inner ℂ (synthesise v x) (synthesise v y) = ∑ i, conj (x i) * y i := by
  classical
  simp only [synthesise, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp hv]
  simp [mul_ite, mul_comm]

lemma character_sum (k l : ZMod D) :
    ∑ i, ZMod.stdAddChar (i*k) * conj (ZMod.stdAddChar (i*l)) =
      if k=l then (D:ℂ) else 0 := by
  simp_rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub, mul_comm _ (k-l)]
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar D (sub_ne_zero.mpr h))

lemma entry_overlap (s : Fin 4) (k l : ZMod D) :
    ∑ i, conj (entry s k i) * entry s l i = if k=l then (D:ℂ) else 0 := by
  have hi (i : ZMod D) :
      conj (entry s k i) * entry s l i = ZMod.stdAddChar (i*l) * conj (ZMod.stdAddChar (i*k)) := by
    by_cases h : i=0
    · fin_cases s <;> simp [h,entry,phase]
    · simp [entry,h,mul_comm]
  simp_rw [hi,character_sum]
  by_cases h : l = k <;> simp [h, Ne.symm]

def beam (v : ZMod D → H) (s : Fin 4) (k : ZMod D) : H :=
  ((Real.sqrt D : ℂ)⁻¹) • synthesise v (entry s k)

lemma beam_orthonormal (v : ZMod D → H) (hv : Orthonormal ℂ v) (s : Fin 4) :
    Orthonormal ℂ (beam v s) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp only [beam,inner_smul_left,inner_smul_right,synth_inner v hv,entry_overlap]
  have hconj : conj ((Real.sqrt D : ℂ)⁻¹) = (Real.sqrt D : ℂ)⁻¹ := by simp
  rw [hconj]
  split_ifs
  · have hd : 0 < (D:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    have hroot : ((Real.sqrt D:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
    have hsq : ((Real.sqrt D:ℝ):ℂ)^2 = (D:ℂ) := by exact_mod_cast Real.sq_sqrt hd.le
    field_simp
    linear_combination -hsq
  · ring

/-- For each seed, finite rank-one projectors onto an orthonormal family, completed by the projection
onto their orthogonal complement. -/
def projected (w : ZMod D → H) : Fin (D+1) → H →L[ℂ] H :=
  Fin.cases (1 - ∑ k, InnerProductSpace.rankOne ℂ (w k) (w k))
    (fun j => InnerProductSpace.rankOne ℂ (w (ZMod.finEquiv D j)) (w (ZMod.finEquiv D j)))

lemma projected_sum (w : ZMod D → H) : ∑ k, projected w k = 1 := by
  rw [Fin.sum_univ_succ]
  change (1 - _) + ∑ j : Fin D, InnerProductSpace.rankOne ℂ _ _ = _
  rw [show (∑ j : Fin D, InnerProductSpace.rankOne ℂ (w (ZMod.finEquiv D j)) (w (ZMod.finEquiv D j))) =
    ∑ k, InnerProductSpace.rankOne ℂ (w k) (w k) from (ZMod.finEquiv D).toEquiv.sum_comp
      (fun k => InnerProductSpace.rankOne ℂ (w k) (w k))]
  exact sub_add_cancel _ _

lemma projected_symmetric (w : ZMod D → H) (k : Fin (D+1)) : (projected w k).IsSymmetric := by
  refine Fin.cases ?_ (fun j => ?_) k
  · change (1 - ∑ k, InnerProductSpace.rankOne ℂ (w k) (w k) : H →L[ℂ] H).IsSymmetric
    intro x y
    change inner ℂ ((1 - ∑ k, InnerProductSpace.rankOne ℂ (w k) (w k) : H →L[ℂ] H) x) y = _
    simp [inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_right, _root_.sum_apply,
      InnerProductSpace.inner_left_rankOne_apply, InnerProductSpace.inner_right_rankOne_apply]
  · exact InnerProductSpace.isSymmetric_rankOne_self _

lemma projected_idempotent (w : ZMod D → H) (hw : Orthonormal ℂ w) (k : Fin (D+1)) :
    IsIdempotentElem (projected w k) := by
  refine Fin.cases ?_ (fun j => InnerProductSpace.isIdempotentElem_rankOne_self (hw.norm_eq_one _)) k
  apply IsIdempotentElem.one_sub
  change (∑ j, InnerProductSpace.rankOne ℂ (w j) (w j)) * (∑ j, InnerProductSpace.rankOne ℂ (w j) (w j)) = _
  simp_rw [sum_mul, mul_sum, ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne,
    orthonormal_iff_ite.mp hw]
  simp [ite_smul]

lemma recording_norm (v : ZMod D → H) (hv : Orthonormal ℂ v) (s : Fin 4) (k : ZMod D) :
    ‖synthesise v (record s k)‖ ≤ Real.sqrt D := by
  apply (Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _)).2
  rw [@norm_sq_eq_re_inner ℂ, synth_inner v hv]
  change (∑ i, conj (record s k i) * record s k i).re ≤ _
  rw [Complex.re_sum]
  calc ∑ i, (conj (record s k i) * record s k i).re ≤ ∑ _i : ZMod D, (1:ℝ) := by
         apply sum_le_sum; intro i _
         by_cases hi : i=0
         · simp [record,hi]
         · have h : ‖record s k i‖ = 1 := by fin_cases s <;> simp [record,hi,phase,AddChar.norm_apply]
           rw [show (conj (record s k i) * record s k i).re = ‖record s k i‖^2 by
             rw [mul_comm,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re],h]; norm_num
       _ = _ := by simp [ZMod.card]

end
end AgnGaussTomo.ProjectiveBasis

end

section
open scoped ENNReal BigOperators ComplexConjugate ComplexOrder
open Finset MeasureTheory BosonicLearn
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open AgnGaussTomo.FourierGradient

namespace AgnGaussTomo.ProjectiveBasis
noncomputable section

variable {n D : ℕ} [NeZero D]

private abbrev Fock (n : ℕ) := Hilbert (Occupation (Fin n))

private def effectArray (v : ZMod D → Fock n) (s : Fin 4) (k : Fin (D+1)) :
    Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ := opArray (projected (beam v s) k)

private lemma buildPOVM (v : ZMod D → Fock n) (hv : Orthonormal ℂ v) :
    ∃ P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin (D+1)),
      IsSeededProjective P ∧ ∀ s k, P.effect {(s,k)} = ((1/4:ℝ):ℂ) • effectArray v s k := by
  classical
  let A (o : Fin 4 × Fin (D+1)) := ((1/4:ℝ):ℂ) • effectArray v o.1 o.2
  have hsum (s : Fin 4) : ∑ k, effectArray v s k = 1 := by
    simp only [effectArray, array_sum, projected_sum, array_one]
  have horth (s : Fin 4) := beam_orthonormal v hv s
  obtain ⟨P,hP⟩ := atomicPOVM A (fun o t z => by
    have hp := array_pos _ (projected_symmetric (beam v o.1) o.2) (projected_idempotent _ (horth _) o.2) t z
    change (testForm t z (effectArray v o.1 o.2)).im = _ ∧ _ at hp
    simp [A, map_smul, Complex.mul_re, Complex.mul_im, hp.1]
    exact le_of_mul_le_mul_left (a:=4) (by norm_num; exact hp.2) (by norm_num)) (by
      rw [Fintype.sum_prod_type]
      simp only [A, ← Finset.smul_sum, hsum, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      norm_num)
  use P
  refine ⟨⟨fun _ => 1/4, effectArray v, fun _ => by norm_num, by norm_num [Fin.sum_univ_four], ?_, ?_, hsum, fun s k => hP (s,k)⟩, fun s k => hP (s,k)⟩
  · intro s k
    exact array_hermitian _ (projected_symmetric _ _)
  · intro s k
    exact array_square _ (projected_idempotent _ (horth _) _)

private lemma outcome_mass (v : ZMod D → Fock n)
    (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin (D+1)))
    (hP : ∀ s k, P.effect {(s,k)} = ((1/4:ℝ):ℂ) • effectArray v s k)
    (ρ : State (Occupation (Fin n))) (s : Fin 4) (k : Fin D) :
    (((P.law ρ.coefficients).real {(s,k.succ)} : ℝ) : ℂ) =
      (1/4:ℂ) * inner ℂ (beam v s (ZMod.finEquiv D k)) (NearVacuumGeometry.stateOp ρ (beam v s (ZMod.finEquiv D k))) := by
  let w := beam v s (ZMod.finEquiv D k)
  let T := NearVacuumGeometry.stateOp ρ
  have hs := NearVacuumGeometry.stateOp_symmetric ρ w w
  change inner ℂ (T w) w = inner ℂ w (T w) at hs
  have hreal : (inner ℂ w (T w)).im = 0 := Complex.conj_eq_iff_im.mp ((inner_conj_symm (T w) w).trans hs)
  have hpos := stateOp_quadratic_nonneg ρ w
  have hb : (∑' i, ∑' j, P.effect {(s,k.succ)} i j * ρ.coefficients j i) =
      (1/4:ℂ) * inner ℂ w (T w) := by
    rw [hP]
    change (∑' i, ∑' j, ((↑(1/4 : ℝ):ℂ) * opArray (InnerProductSpace.rankOne ℂ w w) i j) * _) = _
    simp_rw [mul_assoc, tsum_mul_left, rankOne_trace]
    norm_num [T]
  rw [measureReal_def, P.law_born _ ρ.density _ (measurableSet_singleton _), hb]
  have hnon : 0 ≤ ((1/4:ℂ) * inner ℂ w (T w)).re := by
    norm_num [Complex.mul_re]; exact hpos
  rw [ENNReal.toReal_ofReal hnon]
  apply Complex.ext
  · rfl
  · change 0 = ((1/4:ℂ) * inner ℂ w (T w)).im
    simp [Complex.mul_im,hreal]

private lemma finite_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ZMod D → H) (s : Fin 4) (k : ZMod D) (T : H →L[ℂ] H) :
    inner ℂ (beam v s k) (T (beam v s k)) =
      ∑ i, ∑ j, proj s k i j * inner ℂ (v j) (T (v i)) := by
  let c := (Real.sqrt D : ℂ)⁻¹
  have hconj : conj c = c := by simp [c]
  have hc : c * c = (D:ℂ)⁻¹ := by
    have h : ((Real.sqrt D : ℂ)) ^ 2 = (D:ℂ) := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg D)
    rw [←h, ← inv_pow, sq]
  change inner ℂ (c • _) (T (c • _)) = _
  rw [map_smul,inner_smul_left,inner_smul_right,hconj,←mul_assoc,hc]
  simp only [synthesise,map_sum, map_smul, sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [proj]
  ring

private def obs (v : ZMod D → Fock n) (o : Fin 4 × Fin (D+1)) : Fock n :=
  Fin.cases 0 (fun k => synthesise v (record o.1 (ZMod.finEquiv D k))) o.2

lemma mean_readout (v : ZMod D → Fock n)
    (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin (D+1)))
    (hP : ∀ s k, P.effect {(s,k)} = ((1/4:ℝ):ℂ) • effectArray v s k)
    (ρ : State (Occupation (Fin n))) :
    (∫ o, obs v o ∂(P.law ρ.coefficients)) =
      ∑ i, if i = 0 then 0 else inner ℂ (v i) (NearVacuumGeometry.stateOp ρ (v 0)) • v i := by
  let μ := P.law ρ.coefficients
  have : IsProbabilityMeasure μ := P.law_prob _ ρ.density
  let M (i j : ZMod D) := inner ℂ (v i) (NearVacuumGeometry.stateOp ρ (v j))
  let mass (s : Fin 4) (k : ZMod D) : ℂ := (1/4) * ∑ i, ∑ j, proj s k i j * M j i
  have hx (s : Fin 4) (k : Fin D) : (μ.real {(s,k.succ)} : ℂ) = mass s (ZMod.finEquiv D k) := by
    rw [outcome_mass _ P hP ρ]
    exact congrArg _ (finite_quad v s _ _)
  have hs (s : Fin 4) (k : Fin D) :
      μ.real {(s,k.succ)} • obs v (s,k.succ) =
        ∑ i, (record s (ZMod.finEquiv D k) i * mass s (ZMod.finEquiv D k)) • v i := by
    change μ.real {(s,k.succ)} • (∑ i, record s _ i • v i) = _
    have realsmul (r : ℝ) (x : Fock n) : r • x = (r:ℂ) • x := by
      ext j
      change r • x j = (r:ℂ)*x j
      exact Complex.real_smul
    rw [realsmul, hx, Finset.smul_sum]
    apply sum_congr rfl; intro i _
    rw [smul_smul,mul_comm]
  change ∫ o, obs v o ∂μ = _
  rw [integral_fintype Integrable.of_finite,Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_succ (n:=D)]
  have h0 (s : Fin 4) : obs v (s,0) = 0 := rfl
  simp only [h0, smul_zero, zero_add, hs]
  let f (s : Fin 4) (k i : ZMod D) := record s k i * mass s k
  have hs' (s : Fin 4) :
      ∑ k : Fin D, ∑ i, f s (ZMod.finEquiv D k) i • v i =
      ∑ k : ZMod D, ∑ i, f s k i • v i :=
    (ZMod.finEquiv D).toEquiv.sum_comp (fun k => ∑ i, f s k i • v i)
  change ∑ s, ∑ k, ∑ i, f s (ZMod.finEquiv D k) i • v i = _
  simp_rw [hs', sum_comm (f := fun (k i : ZMod D) => f _ k i • v i), ← sum_smul]
  rw [sum_comm]
  simp_rw [← sum_smul]
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · simp [f,record,hi]
  · simpa only [if_neg hi,f,mass,M] using congrArg (fun z : ℂ => z • v i) (unbiased M i hi)

/-- Four recorded projective bases estimate the off-reference column of an arbitrary state
in any finite orthonormal family of Fock vectors. -/
theorem arbitrary_basis_readout (v : ZMod D → Fock n) (hv : Orthonormal ℂ v) :
    ∃ (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin (D+1)))
      (X : Fin 4 × Fin (D+1) → Fock n), IsSeededProjective P ∧
      (∀ o, ‖X o‖ ≤ Real.sqrt D) ∧ ∀ ρ : State (Occupation (Fin n)),
        (∫ o, X o ∂(P.law ρ.coefficients)) =
          ∑ i, if i = 0 then 0 else inner ℂ (v i) (NearVacuumGeometry.stateOp ρ (v 0)) • v i := by
  obtain ⟨P,hP,hQ⟩ := buildPOVM v hv
  use P,obs v,hP
  refine ⟨?_,mean_readout v P hQ⟩
  rintro ⟨s,k⟩
  exact Fin.cases (by change ‖(0 : Fock n)‖ ≤ _; simp) (fun j => recording_norm v hv s _) k

end
end AgnGaussTomo.ProjectiveBasis

end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal ComplexConjugate BigOperators RealInnerProductSpace Topology

namespace AgnGaussTomo.ProjectiveBasis
noncomputable section

private abbrev H (n : ℕ) := Hilbert (Occupation (Fin n))

/-- In a finite parameter space the range of a real-linear differential and
a prescribed unit vector lie in a complex subspace of controlled dimension.
The first basis vector can be fixed to the prescribed reference vector. -/
lemma adapted_basis {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (q : E) (hq : ‖q‖=1)
    (T : EuclideanSpace ℝ ι →L[ℝ] E) :
    ∃ (D : ℕ) (_ : NeZero D) (v : ZMod D → E), D ≤ 1 + Fintype.card ι ∧
      Orthonormal ℂ v ∧ v 0 = q ∧ ∀ h,
        ∑ i, inner ℂ (v i) (T h) • v i = T h := by
  classical
  let base := EuclideanSpace.basisFun ι ℝ
  let f : Unit ⊕ ι → E := Sum.elim (fun _ => q) (fun i => T (base i))
  let s := (Finset.univ : Finset (Unit ⊕ ι)).image f
  let V := Submodule.span ℂ (s : Set E)
  have hf (i : Unit ⊕ ι) : f i ∈ V := Submodule.subset_span (by simp [s])
  have hqV : q ∈ V := hf (Sum.inl ())
  have hTV (h) : T h ∈ V := by
    rw [← base.sum_repr h, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact (V.restrictScalars ℝ).smul_mem _ (hf (Sum.inr i))
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ s.finite_toSet
  let D := Module.finrank ℂ V
  let qV : V := ⟨q,hqV⟩
  have hqV1 : ‖qV‖ = 1 := hq
  let : NeZero D := ⟨(Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨qV, fun he => by simp [he] at hqV1⟩).ne'⟩
  have hc : D ≤ 1+Fintype.card ι := by
    calc D ≤ s.card := by simpa [V,D] using (finrank_span_le_card (R:=ℂ) (s : Set E))
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = _ := by simp
  have hsing : Orthonormal ℂ (({0} : Set (ZMod D)).domRestrict (fun _ => qV)) :=
    orthonormal_subsingleton_iff.mpr (fun _ => hqV1)
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℂ V = Fintype.card (ZMod D) by rw [ZMod.card]) hsing
  let v (i : ZMod D) : E := b i
  use D, inferInstance, v, hc
  refine ⟨?_,?_,?_⟩
  · rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp b.orthonormal
  · exact congrArg Subtype.val (hb 0 (by simp))
  · intro h
    have he := congrArg V.subtype (b.sum_repr' (⟨T h,hTV h⟩ : V))
    rw [map_sum] at he
    calc ∑ i, inner ℂ (v i) (T h) • v i = ∑ i, V.subtype (inner ℂ (b i) (⟨T h,hTV h⟩ : V) • b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rfl
      _ = _ := he

/-- The real component along a normalized vector vanishes for its derivative. -/
lemma zero_radial {n : ℕ} (θ h : Pspace n) (hθ : ‖θ‖ ≤ 1/8) :
    (inner ℂ (fderiv ℝ (psi (n:=n)) θ h) (psi θ)).re = 0 := by
  obtain ⟨_,hu⟩ := AgnGaussTomo.lemma_3_11
  have hp := ((hu n 1 (by decide) θ hθ).1).differentiableAt (by norm_num)
  have he : (fun y : Pspace n => inner ℂ (psi y) (psi y)) =ᶠ[nhds θ] (fun _ => (1:ℂ)) := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (by linarith : ‖θ‖ < (1:ℝ)/4)] with y hy
    rw [inner_self_eq_norm_sq_to_K, BargmannDerivatives.psi_norm_near y hy]
    norm_num
  have hD := congrArg (fun (L : Pspace n →L[ℝ] ℂ) => L h) (he.fderiv_eq (𝕜:=ℝ))
  change fderiv ℝ (fun y : Pspace n => inner ℂ (psi y) (psi y)) θ h = _ at hD
  rw [fderiv_inner_apply ℂ hp hp, fderiv_const_apply] at hD
  have hr := congrArg Complex.re hD
  rw [Complex.add_re] at hr
  have hs := inner_re_symm (𝕜:=ℂ) (psi θ) (fderiv ℝ (psi (n:=n)) θ h)
  change (inner ℂ (psi θ) _).re + (inner ℂ _ (psi θ)).re = 0 at hr
  change (inner ℂ (psi θ) _).re = (inner ℂ _ (psi θ)).re at hs
  linarith

def back {n : ℕ} (θ : Pspace n) : H n →L[ℝ] Pspace n :=
  letI : InnerProductSpace ℝ (H n) := InnerProductSpace.rclikeToReal ℂ _
  (-2:ℝ) • ContinuousLinearMap.adjoint (fderiv ℝ (psi (n:=n)) θ)

lemma back_inner {n : ℕ} (θ h : Pspace n) (v : H n) :
    inner ℝ h (back θ v) = -2 * (inner ℂ (fderiv ℝ (psi (n:=n)) θ h) v).re := by
  let : InnerProductSpace ℝ (H n) := InnerProductSpace.rclikeToReal ℂ _
  let T := fderiv ℝ (psi (n:=n)) θ
  change inner ℝ h ((-2:ℝ) • (ContinuousLinearMap.adjoint T v)) = _
  rw [real_inner_smul_right]
  exact congrArg (fun x : ℝ => -2 * x) (ContinuousLinearMap.adjoint_inner_right T h v)

lemma back_norm {n : ℕ} (θ : Pspace n) (v : H n) :
    ‖back θ v‖ ≤ 2 * ‖fderiv ℝ (psi (n:=n)) θ‖ * ‖v‖ := by
  let w := back θ v
  let T := fderiv ℝ (psi (n:=n)) θ
  have hp := back_inner θ w v
  change inner ℝ w w = -2 * (inner ℂ (T w) v).re at hp
  rw [real_inner_self_eq_norm_sq] at hp
  have hx : ‖w‖ ^ 2 ≤ 2 * ‖T‖ * ‖v‖ * ‖w‖ := by
    calc ‖w‖^2 = |-2 * (inner ℂ (T w) v).re| := by rw [← hp, abs_of_nonneg (sq_nonneg _)]
      _ = 2 * |(inner ℂ (T w) v).re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (‖T w‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) (by norm_num)
      _ ≤ 2 * ((‖T‖ * ‖w‖) * ‖v‖) := by gcongr; exact T.le_opNorm _
      _ = _ := by ring
  by_cases hw : ‖w‖ = 0
  · change ‖w‖ ≤ _
    rw [hw]
    positivity
  · rw [sq] at hx
    exact le_of_mul_le_mul_right hx (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw))

end
end AgnGaussTomo.ProjectiveBasis

end

section
open MeasureTheory ProbabilityTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal ComplexConjugate BigOperators RealInnerProductSpace Topology

namespace AgnGaussTomo.ProjectiveBasis
noncomputable section



private lemma gradient_column {n D : ℕ} [NeZero D] (θ : Pspace n) (hθ : ‖θ‖ ≤ 1/8)
    (v : ZMod D → H n) (h0 : v 0 = psi θ)
    (hr : ∀ h : Pspace n, ∑ i, inner ℂ (v i) (fderiv ℝ psi θ h) • v i = fderiv ℝ psi θ h)
    (ρ : State (Occupation (Fin n))) :
    back θ (∑ i, if i = 0 then 0 else inner ℂ (v i) (NearVacuumGeometry.stateOp ρ (v 0)) • v i) =
      gradient (fobj ρ.coefficients) θ := by
  classical
  let q := psi θ
  let T := fderiv ℝ (psi (n:=n)) θ
  let u := NearVacuumGeometry.stateOp ρ q
  have hu : (inner ℂ q u).im = 0 := by
    have h := NearVacuumGeometry.stateOp_symmetric ρ q q
    exact Complex.conj_eq_iff_im.mp ((inner_conj_symm u q).trans h)
  apply ext_inner_left ℝ
  intro h
  rw [back_inner,inner_gradient_right,NearVacuumGeometry.fderiv_fobj_apply _ _ _ hθ]
  change -2 * (inner ℂ (T h) (∑ i, if i = 0 then 0 else inner ℂ (v i) (NearVacuumGeometry.stateOp ρ (v 0)) • v i)).re =
    -2 * (inner ℂ (T h) u).re
  congr 1
  have hrec : (inner ℂ (T h) u).re =
      ∑ i, (inner ℂ (v i) u * inner ℂ (T h) (v i)).re := by
    conv_lhs => arg 1; arg 2; rw [← hr h]
    simp only [sum_inner,inner_smul_left,inner_conj_symm,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  rw [hrec,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=0
  · simp only [hi,if_true,inner_zero_right,Complex.zero_re,h0]
    change 0 = (inner ℂ q u * inner ℂ (T h) q).re
    rw [Complex.mul_re,hu,zero_mul,sub_zero,zero_radial θ h hθ,mul_zero]
  · simp only [if_neg hi,inner_smul_right,h0]
    rfl

private lemma card_params (n : ℕ) : Fintype.card (PIdx n) ≤ 2*n+2*n^2 := by
  unfold PIdx
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Fin n × Fin n => p.1 ≤ p.2)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  nlinarith

/-- At every center in the Bargmann ball, a single bounded projective readout
is unbiased for the parameter gradient. The radius constant is uniform over centers,
states and system sizes. -/
theorem center_projective_gradient : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (θ : Pspace n), ‖θ‖ ≤ 1/8 →
    ∃ (D : ℕ) (_ : NeZero D) (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin (D+1)))
      (g : Fin 4 × Fin (D+1) → Pspace n), D ≤ 1 + Fintype.card (PIdx n) ∧
      IsSeededProjective P ∧ (∀ o, ‖g o‖ ≤ C * (n+1)) ∧
      ∀ ρ : State (Occupation (Fin n)), ∫ o, g o ∂(P.law ρ.coefficients) =
        gradient (fobj ρ.coefficients) θ := by
  obtain ⟨c,hc⟩ := AgnGaussTomo.lemma_3_11
  let B := max 1 c
  have hB : 1 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith
  use 4*B, by positivity
  intro n θ hθ
  let T := fderiv ℝ (psi (n:=n)) θ
  have hT : ‖T‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ hBpos.le
    intro x
    have hx := (hc n 1 (by decide) θ hθ).2 (fun _ => x)
    simp only [iteratedFDeriv_one_apply,pow_one,Nat.factorial_one,Nat.cast_one,mul_one,Fin.prod_univ_one] at hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨D,hD,v,hcard,hv,h0,hr⟩ := adapted_basis (psi θ) (BargmannDerivatives.psi_norm_near θ (by linarith)) T
  obtain ⟨P,X,hP,hX,hmean⟩ := arbitrary_basis_readout v hv
  refine ⟨D,hD,P,fun o => back θ (X o),hcard,hP,?_,?_⟩
  · intro o
    have hs : Real.sqrt D ≤ 2 * ((n:ℝ)+1) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have hN : (D:ℝ) ≤ 1+(2*(n:ℝ)+2*(n:ℝ)^2) := by exact_mod_cast hcard.trans (Nat.add_le_add_left (card_params n) 1)
      nlinarith [Nat.cast_nonneg (α:=ℝ) n, sq_nonneg (n:ℝ)]
    calc ‖back θ (X o)‖ ≤ 2*‖T‖*‖X o‖ := back_norm θ _
      _ ≤ 2*B*(2*((n:ℝ)+1)) := by gcongr; exact (hX o).trans hs
      _ = _ := by ring
  · intro ρ
    have : IsProbabilityMeasure (P.law ρ.coefficients) := P.law_prob _ ρ.density
    rw [ContinuousLinearMap.integral_comp_comm _ Integrable.of_finite, hmean]
    exact gradient_column θ hθ v h0 hr ρ

end
end AgnGaussTomo.ProjectiveBasis

end

section
open MeasureTheory BosonicLearn
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal BigOperators
namespace AgnGaussTomo.ProjectiveBasis
noncomputable section

/-- Relabel a finite POVM along an embedding. Unused labels have zero effect. -/
private def padded {I O O' : Type} [DecidableEq I] [MeasurableSpace O] [Nonempty O] [MeasurableSpace O']
    (P : FockPOVM I O) (f : O → O') (hf : Measurable f) : FockPOVM I O' := by
  classical
  refine {
    effect := fun B => if f ⁻¹' B = ∅ then 0 else P.effect (f ⁻¹' B)
    effect_form := ?_
    effect_univ := ?_
    law := fun ρ => (P.law ρ).map f
    law_prob := fun X hX => by have := P.law_prob X hX; exact Measure.isProbabilityMeasure_map hf.aemeasurable
    law_born := ?_ }
  · intro B hB t z
    split_ifs
    · simp; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    · exact P.effect_form _ (hf hB) _ _
  · simpa using P.effect_univ
  · intro X hX B hB
    rw [Measure.map_apply hf hB]
    split_ifs with h
    · simp [h]
    · exact P.law_born _ hX _ (hf hB)

private lemma pad_seeded {n b b' : ℕ} [NeZero b] (e : Fin b ↪ Fin b')
    (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin b)) (hP : IsSeededProjective P) :
    IsSeededProjective (padded P (Function.Embedding.prodMap (Function.Embedding.refl _) e)
      (measurable_of_finite _)) := by
  classical
  obtain ⟨p,Q,hp,hsum,hh,hi,hQ,hM⟩ := hP
  let Q' (s : Fin 4) := Function.extend e (Q s) 0
  have hgood (s k) : Q' s (e k) = Q s k := e.injective.extend_apply _ _ _
  have hbad (s : Fin 4) {k : Fin b'} (hk : k ∉ Set.range e) : Q' s k = 0 :=
    Function.extend_apply' _ _ _ hk
  refine ⟨p,Q',hp,hsum,?_,?_,?_,?_⟩
  · intro s k i j
    by_cases hk : k ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hk; simpa only [hgood] using hh s k i j
    · simp [hbad s hk]
  · intro s k i j
    by_cases hk : k ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hk; simpa only [hgood] using hi s k i j
    · simp [hbad s hk]
  · intro s
    have he := tsum_extend_zero e.injective (Q s)
    simpa [Q',tsum_fintype] using he.trans (by rw [tsum_fintype,hQ])
  · intro s k
    let f := Function.Embedding.prodMap (Function.Embedding.refl (Fin 4)) e
    change (if f ⁻¹' {(s,k)} = ∅ then 0 else P.effect (f ⁻¹' {(s,k)})) = _
    by_cases hk : k ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hk
      have he : f ⁻¹' {(s,e j)} = {(s,j)} := by
        ext x
        change f x = f (s,j) ↔ x = (s,j)
        exact f.injective.eq_iff
      simp [he,hgood,hM]
    · have he : f ⁻¹' {(s,k)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro o ho
        exact hk ⟨o.2,congrArg Prod.snd (show f o = (s,k) from ho)⟩
      simp [he,hbad s hk]

/-- At all centers, a common finite alphabet suffices for the same bounded
unbiased projective gradient oracle. -/
theorem fixed_projective_gradient : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∀ θ : Pspace n, ‖θ‖ ≤ 1/8 →
    ∃ (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1)))
      (g : Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1) → Pspace n),
      IsSeededProjective P ∧ (∀ o, ‖g o‖ ≤ C*(n+1)) ∧ ∀ ρ : State (Occupation (Fin n)),
        ∫ o, g o ∂(P.law ρ.coefficients) = gradient (fobj ρ.coefficients) θ := by
  classical
  obtain ⟨C,hC,h⟩ := center_projective_gradient
  use C,hC
  intro n θ hθ
  obtain ⟨D,hD,P,g,hcard,hP,hg,hmean⟩ := h n θ hθ
  let j := Fin.castLEEmb (Nat.succ_le_succ hcard)
  let e : Fin 4 × Fin (D+1) ↪ Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1) :=
    Function.Embedding.prodMap (Function.Embedding.refl _) j
  let g' := Function.extend e g 0
  let P' := padded P e (measurable_of_finite _)
  refine ⟨P',g',pad_seeded j P hP,?_,?_⟩
  · intro o
    by_cases ho : o ∈ Set.range e
    · obtain ⟨o,rfl⟩ := ho
      simpa only [g',e.injective.extend_apply] using hg o
    · rw [show g' o = 0 from Function.extend_apply' _ _ _ ho,norm_zero]
      positivity
  · intro ρ
    have : IsProbabilityMeasure (P.law ρ.coefficients) := P.law_prob _ ρ.density
    change ∫ o, g' o ∂((P.law ρ.coefficients).map e) = _
    rw [integral_map (measurable_of_finite e).aemeasurable Integrable.of_finite.aestronglyMeasurable]
    simpa only [g',e.injective.extend_apply] using hmean ρ
end
end AgnGaussTomo.ProjectiveBasis

end

open AgnGaussTomo BosonicLearn MeasureTheory
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem solution : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ∀ θ : Pspace n, ‖θ‖ ≤ 1/8 →
    ∃ (P : FockPOVM (Occupation (Fin n)) (Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1)))
      (g : Fin 4 × Fin ((1 + Fintype.card (PIdx n))+1) → Pspace n),
      IsSeededProjective P ∧ (∀ o, ‖g o‖ ≤ C*(n+1)) ∧ ∀ ρ : State (Occupation (Fin n)),
        ∫ o, g o ∂(P.law ρ.coefficients) = gradient (fobj ρ.coefficients) θ :=
  AgnGaussTomo.ProjectiveBasis.fixed_projective_gradient
