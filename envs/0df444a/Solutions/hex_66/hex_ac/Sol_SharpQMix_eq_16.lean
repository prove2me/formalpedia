-- Prove2me | solution 1 for SharpQMix.eq_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:58:30.52207+00:00
-- url     : https://prove2.me/submissions/41b9cb49-884b-4677-a740-821bf32bbbc3

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_6e.hex_78.Thm_SharpQMix_eq_8
import Theorems.hex_27.hex_c2.Thm_SharpQMix_eq_15
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

open SharpQMix

namespace SQM16


/-- Antiderivative of `1/(t(q+pt))` on `(0,∞)`. -/
lemma hasDerivAt_F (p q x : ℝ) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -Real.log (p + q * t⁻¹) / q) (1 / (x * (q + p * x))) x := by
  have hpos : 0 < p + q * x⁻¹ := by positivity
  have h1 : HasDerivAt (fun t : ℝ => p + q * t⁻¹) (q * (-(x ^ 2)⁻¹)) x :=
    ((hasDerivAt_inv hx.ne').const_mul q).const_add p
  refine ((h1.log hpos.ne').neg.div_const q).congr_deriv ?_
  have hx' : x ≠ 0 := hx.ne'
  have hpx : p * x + q ≠ 0 := by positivity
  have hqpx : q + p * x ≠ 0 := by positivity
  have e : p + q * x⁻¹ = (p * x + q) / x := by field_simp
  rw [e]
  field_simp
  ring

lemma calc_part (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun t : ℝ => 1 / ((1 - p) + p * t)) (Set.Ioc 0 1) ∧
    IntegrableOn (fun t : ℝ => 1 / (t * ((1 - p) + p * t))) (Set.Ioi 1) ∧
    p * (1 - p) * (∫ t in Set.Ioc (0 : ℝ) 1, 1 / ((1 - p) + p * t)) +
        p * (1 - p) * (∫ t in Set.Ioi (1 : ℝ), 1 / (t * ((1 - p) + p * t))) =
      -(1 - p) * Real.log (1 - p) - p * Real.log p ∧
    -(1 - p) * Real.log (1 - p) - p * Real.log p = Real.binEntropy p := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  -- the first integrand is continuous on `[0,1]`
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / (q + p * t)) (Set.Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_)
    have : 0 ≤ x := hx.1
    nlinarith
  have hint1 : IntegrableOn (fun t : ℝ => 1 / (q + p * t)) (Set.Ioc 0 1) :=
    (hcont1.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  -- value of the first integral
  have hval1 : ∫ t in Set.Ioc (0 : ℝ) 1, 1 / (q + p * t) = -Real.log q / p := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => Real.log (q + p * t) / p) (1 / (q + p * x)) x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : 0 < q + p * x := by nlinarith [hx.1]
      refine ((((hasDerivAt_id x).const_mul p).const_add q).log hpos.ne').div_const p
        |>.congr_deriv ?_
      have hp' : p ≠ 0 := hp0.ne'
      have hne : q + p * x ≠ 0 := hpos.ne'
      field_simp
      simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)]
    have : q + p * 1 = 1 := by rw [hq]; ring
    simp only [mul_zero, add_zero, this, Real.log_one]
    ring
  -- the second integral
  have hderiv2 : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => -Real.log (p + q * t⁻¹) / q) (1 / (x * (q + p * x))) x :=
    fun x hx => hasDerivAt_F p q x hp0 hq0 (lt_of_lt_of_le one_pos hx)
  have hlim : Tendsto (fun t : ℝ => -Real.log (p + q * t⁻¹) / q) atTop
      (𝓝 (-Real.log (p + q * 0) / q)) := by
    have h1 : Tendsto (fun t : ℝ => p + q * t⁻¹) atTop (𝓝 (p + q * 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul q)
    have h2 := (Real.continuousAt_log (by simp; exact hp0.ne')).tendsto.comp h1
    exact (h2.neg).div_const q
  have hint2 : IntegrableOn (fun t : ℝ => 1 / (t * (q + p * t))) (Set.Ioi 1) := by
    refine integrableOn_Ioi_deriv_of_nonneg' hderiv2 (fun x hx => ?_) hlim
    have hx1 : (1 : ℝ) < x := hx
    have : 0 < x * (q + p * x) := by
      have : 0 < x := by linarith
      positivity
    positivity
  have hval2 : ∫ t in Set.Ioi (1 : ℝ), 1 / (t * (q + p * t)) = -Real.log p / q := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv2 hint2 hlim]
    have : p + q * (1 : ℝ)⁻¹ = 1 := by rw [hq]; ring
    simp only [mul_zero, add_zero, this, Real.log_one, neg_zero, zero_div, sub_zero]
  refine ⟨hint1, hint2, ?_, ?_⟩
  · rw [hval1, hval2]
    field_simp
    ring
  · rw [Real.binEntropy, Real.log_inv, Real.log_inv, hq]
    ring


variable {n : Type} [Fintype n] [DecidableEq n]

/-- The functional calculus of a Hermitian matrix in its eigenbasis. -/
lemma cfc_diag (B : Matrix n n ℂ) (hB : B.IsHermitian) (g : ℝ → ℝ) :
    cfc g B = (hB.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun k => ((g (hB.eigenvalues k) : ℝ) : ℂ)) *
        star (hB.eigenvectorUnitary : Matrix n n ℂ) := by
  rw [hB.cfc_eq g]
  simp [Matrix.IsHermitian.cfc, Function.comp_def]

/-- The spectral theorem in the same form. -/
lemma spec_diag (B : Matrix n n ℂ) (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) *
        star (hB.eigenvectorUnitary : Matrix n n ℂ) := by
  conv_lhs => rw [hB.spectral_theorem]
  simp [Function.comp_def]

/-- A commutator with `V D V⋆` in the basis `V`. -/
lemma comm_conj (X V : Matrix n n ℂ) (hV1 : star V * V = 1) (hV2 : V * star V = 1)
    (d : n → ℂ) :
    comm X (V * diagonal d * star V) =
      V * (Matrix.of fun k l => (star V * X * V) k l * (d l - d k)) * star V := by
  have e : (Matrix.of fun k l => (star V * X * V) k l * (d l - d k)) =
      (star V * X * V) * diagonal d - diagonal d * (star V * X * V) := by
    ext k l
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  rw [e]
  have h1 : V * (star V * X * V * diagonal d) * star V = X * (V * diagonal d * star V) := by
    simp only [← Matrix.mul_assoc, hV2, Matrix.one_mul]
  have h2 : V * (diagonal d * (star V * X * V)) * star V = (V * diagonal d * star V) * X := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ V (star V), hV2, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  rfl

/-- If `0 ≤ A ≤ B` and `b_k = 0`, then row and column `k` of `A` vanish in the eigenbasis of `B`. -/
lemma zero_entries (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hBA : (B - A).PosSemidef)
    (hB : B.IsHermitian) (k : n) (hk : hB.eigenvalues k = 0) (l : n) :
    (star (hB.eigenvectorUnitary : Matrix n n ℂ) * A * (hB.eigenvectorUnitary : Matrix n n ℂ)) k l = 0 ∧
    (star (hB.eigenvectorUnitary : Matrix n n ℂ) * A * (hB.eigenvectorUnitary : Matrix n n ℂ)) l k = 0 := by
  set V : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hV
  have hV1 : star V * V = 1 := Unitary.star_mul_self_of_mem (hB.eigenvectorUnitary).prop
  have hV2 : V * star V = 1 := Unitary.mul_star_self_of_mem (hB.eigenvectorUnitary).prop
  set A' := star V * A * V with hA'
  have hA'psd : A'.PosSemidef := by
    have := hA.conjTranspose_mul_mul_same V
    simpa [hA', Matrix.star_eq_conjTranspose] using this
  have hBD : star V * B * V = diagonal (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) := by
    conv_lhs => rw [spec_diag B hB]
    rw [← hV]
    simp only [← Matrix.mul_assoc, hV1, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV1, Matrix.mul_one]
  have hDA : (diagonal (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) - A').PosSemidef := by
    have := hBA.conjTranspose_mul_mul_same V
    have e : Vᴴ * (B - A) * V = diagonal (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) - A' := by
      rw [← hBD, hA', Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]
    rwa [e] at this
  have hkk : A' k k = 0 := by
    have h1 : 0 ≤ A' k k := hA'psd.diag_nonneg
    have h2 : 0 ≤ (diagonal (fun k => ((hB.eigenvalues k : ℝ) : ℂ)) - A') k k := hDA.diag_nonneg
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, hk, Complex.ofReal_zero,
      zero_sub] at h2
    exact le_antisymm (neg_nonneg.mp h2) h1
  have hcol : A' *ᵥ Pi.single k 1 = 0 := by
    rw [← hA'psd.dotProduct_mulVec_zero_iff]
    simp [dotProduct, Pi.single_apply, hkk]
  have hlk : A' l k = 0 := by
    have := congrFun hcol l
    simpa [Matrix.mulVec_single_one] using this
  refine ⟨?_, hlk⟩
  have hH : A'ᴴ = A' := hA'psd.1
  have : A' k l = star (A' l k) := by
    conv_lhs => rw [← hH]
    rfl
  rw [this, hlk, star_zero]

lemma comm_smul_left (s : ℂ) (X Y : Matrix n n ℂ) : comm (s • X) Y = s • comm X Y := by
  simp only [SharpQMix.comm, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- The perturbed commutators converge to `[A, log B]`. -/
lemma tendsto_comm (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hBA : (B - A).PosSemidef)
    (hBpsd : B.PosSemidef) (c : ℝ → ℝ) (hc : Tendsto c (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun η : ℝ => comm ((((c η)⁻¹ : ℝ) : ℂ) • A)
        (cfc (fun x => Real.log ((c η)⁻¹ * (x + η))) B))
      (𝓝[>] 0) (𝓝 (comm A (cfc Real.log B))) := by
  have hB : B.IsHermitian := hBpsd.1
  set V : Matrix n n ℂ := (hB.eigenvectorUnitary : Matrix n n ℂ) with hV
  have hV1 : star V * V = 1 := Unitary.star_mul_self_of_mem (hB.eigenvectorUnitary).prop
  have hV2 : V * star V = 1 := Unitary.mul_star_self_of_mem (hB.eigenvectorUnitary).prop
  set b := hB.eigenvalues with hb
  set A' := star V * A * V with hA'
  set M : (ℝ → ℝ) → Matrix n n ℂ := fun g =>
    Matrix.of fun k l => A' k l * (((g (b l) : ℝ) : ℂ) - ((g (b k) : ℝ) : ℂ)) with hM
  have hrep : ∀ g : ℝ → ℝ, comm A (cfc g B) = V * M g * star V := by
    intro g
    rw [cfc_diag B hB g, comm_conj A V hV1 hV2]
  have hfun : (fun η : ℝ => comm ((((c η)⁻¹ : ℝ) : ℂ) • A)
        (cfc (fun x => Real.log ((c η)⁻¹ * (x + η))) B)) =
      fun η => (((c η)⁻¹ : ℝ) : ℂ) • (V * M (fun x => Real.log ((c η)⁻¹ * (x + η))) * star V) := by
    funext η
    rw [comm_smul_left, hrep]
  rw [hfun, hrep]
  have hs : Tendsto (fun η : ℝ => (((c η)⁻¹ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun η => (c η)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 (1:ℝ)⁻¹) := hc.inv₀ one_ne_zero
    rw [inv_one] at h1
    have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
    rw [Complex.ofReal_one] at h2
    exact h2
  have hη : Tendsto (fun η : ℝ => η) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hent : ∀ x : ℝ, 0 < x →
      Tendsto (fun η : ℝ => Real.log ((c η)⁻¹ * (x + η))) (𝓝[>] 0) (𝓝 (Real.log x)) := by
    intro x hx
    have h1 : Tendsto (fun η : ℝ => (c η)⁻¹ * (x + η)) (𝓝[>] 0) (𝓝 ((1:ℝ)⁻¹ * (x + 0))) :=
      (hc.inv₀ one_ne_zero).mul (tendsto_const_nhds.add hη)
    simp only [inv_one, one_mul, add_zero] at h1
    exact (Real.continuousAt_log hx.ne').tendsto.comp h1
  have hMt : Tendsto (fun η : ℝ => M (fun x => Real.log ((c η)⁻¹ * (x + η)))) (𝓝[>] 0)
      (𝓝 (M Real.log)) := by
    refine tendsto_pi_nhds.2 (fun k => tendsto_pi_nhds.2 (fun l => ?_))
    simp only [hM, Matrix.of_apply]
    by_cases h0 : b k = 0 ∨ b l = 0
    · have hz : A' k l = 0 := by
        rcases h0 with h0 | h0
        · exact (zero_entries A B hA hBA hB k h0 l).1
        · exact (zero_entries A B hA hBA hB l h0 k).2
      simp only [hz, zero_mul]
      exact tendsto_const_nhds
    · push Not at h0
      have hk : 0 < b k := lt_of_le_of_ne (hBpsd.eigenvalues_nonneg k) (Ne.symm h0.1)
      have hl : 0 < b l := lt_of_le_of_ne (hBpsd.eigenvalues_nonneg l) (Ne.symm h0.2)
      have tk := (Complex.continuous_ofReal.tendsto _).comp (hent (b k) hk)
      have tl := (Complex.continuous_ofReal.tendsto _).comp (hent (b l) hl)
      exact (tl.sub tk).const_mul (A' k l)
  have := hs.smul ((hMt.const_mul V).mul_const (star V))
  simpa using this



/-- The bound of Eq. (16) when `σ > 0`, tested against a unitary `U`. -/
lemma pd_bound (ρ σ : Matrix n n ℂ) (p : ℝ) (hρ : IsDensity ρ) (hσ : IsDensity σ)
    (hσpos : σ.PosDef) (hp0 : 0 < p) (hp1 : p < 1) (U : Matrix n n ℂ)
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖(comm ((p : ℂ) • ρ) (matLog ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ)) * U).trace‖ ≤
      Real.binEntropy p := by
  have h8 := SharpQMix.eq_8 ρ σ p hρ hσ hσpos hp0 hp1
  obtain ⟨hI1, hI2, hval, hbin⟩ := calc_part p hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  set C := comm ((p : ℂ) • ρ) (matLog ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ)) with hC
  set f : ℝ → ℂ := fun t => ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ with hf
  set P : ℝ → Matrix n n ℂ := fun t => layerProj ρ σ t with hP
  set g : n → n → ℝ → ℂ := fun i k t => f t * comm σ (P t) i k with hg
  have hgi : ∀ i k, IntegrableOn (g i k) (Set.Ioi 0) := fun i k => (h8 i k).1
  have hCval : ∀ i k, C i k = -((p * (1 - p) : ℝ) : ℂ) * ∫ t in Set.Ioi (0:ℝ), g i k t :=
    fun i k => (h8 i k).2
  set G : ℝ → ℂ := fun t => ∑ i, ∑ k, g i k t * U k i with hG
  have hGi : IntegrableOn G (Set.Ioi 0) := by
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ?_))
    exact (hgi i k).mul_const (U k i)
  have htr : (C * U).trace = -((p * (1 - p) : ℝ) : ℂ) * ∫ t in Set.Ioi (0:ℝ), G t := by
    rw [hG, integral_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun k _ => (hgi i k).mul_const (U k i)))]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun k _ => (hgi i k).mul_const (U k i)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hCval, integral_mul_const]
    ring
  have hGeq : ∀ t, G t = f t * (comm σ (P t) * U).trace := by
    intro t
    simp only [hG, hg, Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    ring
  set H : ℝ → ℝ := fun t => 1 / ((1 - p) + p * t) * min 1 t⁻¹ with hH
  have hbound : ∀ t ∈ Set.Ioi (0:ℝ), ‖G t‖ ≤ H t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hden : 0 < (1 - p) + p * t := by positivity
    rw [hGeq, norm_mul]
    have hf' : ‖f t‖ = 1 / ((1 - p) + p * t) := by
      simp only [hf]
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, one_div]
    rw [hf']
    have hdual : ‖(comm σ (P t) * U).trace‖ ≤ WildeQIT.traceNorm (comm σ (P t)) :=
      (BenyOreshkov.AQEC.traceNorm_dual (comm σ (P t))).1.2 ⟨U, hU, rfl⟩
    have h15 := SharpQMix.eq_15 ρ σ hρ hσ t ht0
    exact mul_le_mul_of_nonneg_left (hdual.trans h15) (by positivity)
  have hH1 : ∀ t ∈ Set.Ioc (0:ℝ) 1, H t = 1 / ((1 - p) + p * t) := by
    intro t ht
    simp only [hH]
    rw [min_eq_left (one_le_inv_iff₀.mpr ⟨ht.1, ht.2⟩), mul_one]
  have hH2 : ∀ t ∈ Set.Ioi (1:ℝ), H t = 1 / (t * ((1 - p) + p * t)) := by
    intro t ht
    have ht1 : (1:ℝ) < t := ht
    simp only [hH]
    rw [min_eq_right (inv_le_one_of_one_le₀ (le_of_lt ht1))]
    have : (0:ℝ) < t := by linarith
    have hden : 0 < (1 - p) + p * t := by positivity
    field_simp
  have hHi1 : IntegrableOn H (Set.Ioc 0 1) :=
    hI1.congr_fun (fun t ht => (hH1 t ht).symm) measurableSet_Ioc
  have hHi2 : IntegrableOn H (Set.Ioi 1) :=
    hI2.congr_fun (fun t ht => (hH2 t ht).symm) measurableSet_Ioi
  have hunion : Set.Ioi (0:ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hHi : IntegrableOn H (Set.Ioi 0) := by
    rw [hunion]
    exact hHi1.union hHi2
  have hHint : ∫ t in Set.Ioi (0:ℝ), H t = (∫ t in Set.Ioc (0 : ℝ) 1, 1 / ((1 - p) + p * t)) +
      ∫ t in Set.Ioi (1 : ℝ), 1 / (t * ((1 - p) + p * t)) := by
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hHi1 hHi2,
      setIntegral_congr_fun measurableSet_Ioc hH1, setIntegral_congr_fun measurableSet_Ioi hH2]
  rw [htr, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < p * (1 - p))]
  calc p * (1 - p) * ‖∫ t in Set.Ioi (0:ℝ), G t‖ ≤ p * (1 - p) * ∫ t in Set.Ioi (0:ℝ), ‖G t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ p * (1 - p) * ∫ t in Set.Ioi (0:ℝ), H t := by
        refine mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hGi.norm hHi measurableSet_Ioi hbound) (by positivity)
    _ = Real.binEntropy p := by rw [hHint, mul_add, hval, hbin]


/-- Eq. (16) for every admissible pair. -/
lemma main_bound (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hBA : (B - A).PosSemidef)
    (hB1 : B.trace = 1) (p : ℝ) (hp : A.trace.re = p) :
    WildeQIT.traceNorm (comm A (matLog B)) ≤ Real.binEntropy p := by
  -- the trace of `A` is the real number `p ∈ [0,1]`
  have hAtr := hA.trace_nonneg
  rw [Complex.nonneg_iff] at hAtr
  have htrA : A.trace = (p : ℂ) := by
    apply Complex.ext
    · simp [hp]
    · simp [← hAtr.2]
  have hp0 : 0 ≤ p := by rw [← hp]; exact hAtr.1
  have htrBA : (B - A).trace = ((1 - p : ℝ) : ℂ) := by
    rw [Matrix.trace_sub, hB1, htrA]
    push_cast
    ring
  have hp1 : p ≤ 1 := by
    have h := hBA.trace_nonneg
    rw [Complex.nonneg_iff, htrBA] at h
    simpa using h.1
  have hBpsd : B.PosSemidef := by
    have := hA.add hBA
    simpa using this
  have hBsa : IsSelfAdjoint B := hBpsd.1
  rcases eq_or_lt_of_le hp0 with h0 | h0
  · -- `p = 0` forces `A = 0`
    have hA0 : A = 0 := hA.trace_eq_zero_iff.mp (by rw [htrA, ← h0]; simp)
    rw [hA0, ← h0, Real.binEntropy_zero]
    simp [SharpQMix.comm, WildeQIT.traceNorm]
  rcases eq_or_lt_of_le hp1 with h1 | h1
  · -- `p = 1` forces `A = B`
    have hBA0 : B - A = 0 := hBA.trace_eq_zero_iff.mp (by rw [htrBA, h1]; simp)
    have hBA' : B = A := sub_eq_zero.mp hBA0
    have hc : A * matLog A = matLog A * A := ((Commute.refl A).cfc_real Real.log).eq.symm
    rw [hBA', h1, Real.binEntropy_one]
    simp [SharpQMix.comm, hc, WildeQIT.traceNorm]
  -- `0 < p < 1`: the trace norm is attained at a unitary `U`
  obtain ⟨⟨⟨U, hU, hUeq⟩, -⟩, -⟩ := BenyOreshkov.AQEC.traceNorm_dual (comm A (matLog B))
  rw [hUeq]
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set c : ℝ → ℝ := fun η => 1 + N * η with hcdef
  have hc1 : ∀ η, 0 < η → 1 ≤ c η := fun η hη => by
    simp only [hcdef]; nlinarith
  -- the perturbed bound for every `η > 0`
  have hbound : ∀ η : ℝ, 0 < η →
      ‖(comm ((((c η)⁻¹ : ℝ) : ℂ) • A) (cfc (fun x => Real.log ((c η)⁻¹ * (x + η))) B) * U).trace‖
        ≤ Real.binEntropy (p / c η) := by
    intro η hη
    have hc : 1 ≤ c η := hc1 η hη
    have hcpos : 0 < c η := by linarith
    have hcp : 0 < c η - p := by linarith
    set ρ : Matrix n n ℂ := ((p⁻¹ : ℝ) : ℂ) • A with hρdef
    set σ : Matrix n n ℂ := ((((c η) - p)⁻¹ : ℝ) : ℂ) • (B - A + ((η : ℝ) : ℂ) • 1) with hσdef
    have hρ : IsDensity ρ := by
      refine ⟨hA.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hp0)), ?_⟩
      rw [hρdef, Matrix.trace_smul, htrA, smul_eq_mul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ h0.ne', Complex.ofReal_one]
    have hηpsd : (((η : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hη.le)
    have hηpd : (((η : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr hη)
    have hσ : IsDensity σ := by
      refine ⟨(hBA.add hηpsd).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hcp.le)), ?_⟩
      rw [hσdef, Matrix.trace_smul, Matrix.trace_add, htrBA, Matrix.trace_smul, Matrix.trace_one,
        smul_eq_mul, smul_eq_mul]
      have : ((1 - p : ℝ) : ℂ) + ((η : ℝ) : ℂ) * ((Fintype.card n : ℕ) : ℂ) = ((c η - p : ℝ) : ℂ) := by
        simp only [hcdef, hN]
        push_cast
        ring
      rw [this, ← Complex.ofReal_mul, inv_mul_cancel₀ hcp.ne', Complex.ofReal_one]
    have hσpos : σ.PosDef :=
      (Matrix.PosDef.posSemidef_add hBA hηpd).smul (Complex.zero_lt_real.mpr (inv_pos.mpr hcp))
    have hpη0 : 0 < p / c η := div_pos h0 hcpos
    have hpη1 : p / c η < 1 := (div_lt_one hcpos).mpr (by linarith)
    have hb := pd_bound ρ σ (p / c η) hρ hσ hσpos hpη0 hpη1 U hU
    -- identify the perturbed pair
    have e1 : ((p / c η : ℝ) : ℂ) • ρ = (((c η)⁻¹ : ℝ) : ℂ) • A := by
      rw [hρdef, smul_smul, ← Complex.ofReal_mul]
      congr 2
      field_simp
    have e2 : ((p / c η : ℝ) : ℂ) • ρ + ((1 - p / c η : ℝ) : ℂ) • σ =
        (((c η)⁻¹ : ℝ) : ℂ) • (B + ((η : ℝ) : ℂ) • 1) := by
      rw [e1, hσdef, smul_smul, ← Complex.ofReal_mul]
      have : (1 - p / c η) * (c η - p)⁻¹ = (c η)⁻¹ := by
        field_simp
      rw [this, ← smul_add]
      congr 1
      abel
    have e3 : cfc (fun x => (c η)⁻¹ * (x + η)) B = (((c η)⁻¹ : ℝ) : ℂ) • (B + ((η : ℝ) : ℂ) • 1) := by
      rw [cfc_const_mul _ _ B (by fun_prop), cfc_add_const _ _ B (by fun_prop) hBsa,
        cfc_id' ℝ B hBsa, Algebra.algebraMap_eq_smul_one, Complex.coe_smul, Complex.coe_smul]
    have e4 : matLog ((((c η)⁻¹ : ℝ) : ℂ) • (B + ((η : ℝ) : ℂ) • 1)) =
        cfc (fun x => Real.log ((c η)⁻¹ * (x + η))) B := by
      rw [← e3, matLog]
      exact (cfc_comp Real.log (fun x => (c η)⁻¹ * (x + η)) B hBsa
        ((Matrix.finite_real_spectrum.image _).continuousOn _) (by fun_prop)).symm
    rw [e2, e4, e1] at hb
    exact hb
  -- pass to the limit `η → 0⁺`
  have hc : Tendsto c (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto c (𝓝 0) (𝓝 (1 + N * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_id)
    rw [mul_zero, add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hlimL : Tendsto (fun η : ℝ =>
      ‖(comm ((((c η)⁻¹ : ℝ) : ℂ) • A) (cfc (fun x => Real.log ((c η)⁻¹ * (x + η))) B) * U).trace‖)
      (𝓝[>] 0) (𝓝 ‖(comm A (matLog B) * U).trace‖) := by
    have h := tendsto_comm A B hA hBA hBpsd c hc
    have hcont : Continuous (fun X : Matrix n n ℂ => ‖(X * U).trace‖) :=
      ((continuous_id.mul continuous_const).matrix_trace).norm
    exact (hcont.tendsto _).comp h
  have hlimR : Tendsto (fun η : ℝ => Real.binEntropy (p / c η)) (𝓝[>] 0)
      (𝓝 (Real.binEntropy p)) := by
    have h1 : Tendsto (fun η => p / c η) (𝓝[>] (0:ℝ)) (𝓝 (p / 1)) := tendsto_const_nhds.div hc one_ne_zero
    rw [div_one] at h1
    exact (Real.binEntropy_continuous.tendsto p).comp h1
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (eventually_nhdsWithin_of_forall (fun η hη => hbound η hη))

end SQM16

/-- **Eq. (16)**: `‖[A, log B]‖₁ ≤ h₂(p)` for `0 ≤ A ≤ B`, `Tr B = 1`, `p = Tr A`, together with the
evaluation of the two integrals in (16). -/
theorem solution {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (hB1 : B.trace = 1)
    (p : ℝ) (hp : A.trace.re = p) :
    WildeQIT.traceNorm (comm A (matLog B)) ≤ Real.binEntropy p ∧
    (0 < p → p < 1 →
      IntegrableOn (fun t : ℝ => 1 / ((1 - p) + p * t)) (Set.Ioc 0 1) ∧
      IntegrableOn (fun t : ℝ => 1 / (t * ((1 - p) + p * t))) (Set.Ioi 1) ∧
      p * (1 - p) * (∫ t in Set.Ioc (0 : ℝ) 1, 1 / ((1 - p) + p * t)) +
          p * (1 - p) * (∫ t in Set.Ioi (1 : ℝ), 1 / (t * ((1 - p) + p * t))) =
        -(1 - p) * Real.log (1 - p) - p * Real.log p ∧
      -(1 - p) * Real.log (1 - p) - p * Real.log p = Real.binEntropy p) :=
  ⟨SQM16.main_bound A B hA hBA hB1 p hp, fun hp0 hp1 => SQM16.calc_part p hp0 hp1⟩
