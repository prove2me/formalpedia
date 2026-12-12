-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Dependency50.P09.geometric_state_continuity
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T00:16:02.260863+00:00
-- url     : https://prove2.me/submissions/cb4b6f43-aaf6-4437-898f-1ad22632e04e

import Definitions.hex_f9.hex_07.Def_QAlgorithms_Papers_Independent_Dependency50_P09

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder Topology MatrixOrder Matrix.Norms.L2Operator
open Set Filter Matrix
open QAlgorithms
open QAlgorithms.Papers.Independent.Dependency50.P09
open QAlgorithms.Papers.Independent.Information100.P71 (supportPower SupportIncluded)

open Real

/- The scalar estimate for a probability distribution on positive eigenvalues. -/

private lemma geo_ratio (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    (1+p)/(1-p) ≤ (3 : ℝ) ^ (2*p) := by
  let f := fun x : ℝ => Real.log (1+x) - Real.log (1-x)
  have hDeriv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1/2)) :
      HasDerivAt f (2 / (1-x^2)) x := by
    have hp1 : 0 < 1 + x := by linarith [hx.1]
    have hm1 : 0 < 1 - x := by linarith [hx.2]
    have ha := ((hasDerivAt_id x).const_add 1).log hp1.ne'
    have hb := ((hasDerivAt_id x).const_sub 1).log hm1.ne'
    have he : 1/(1+x) - (-1)/(1-x) = 2/(1-x^2) := by
      rw [show 1-x^2 = (1+x)*(1-x) by ring]
      field_simp
      ring
    rw [← he]
    exact ha.sub hb
  have hd : DifferentiableOn ℝ f (Icc (0 : ℝ) (1/2)) :=
    fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt
  have hc : ConvexOn ℝ (Icc (0 : ℝ) (1/2)) f := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc ..) hd.continuousOn
      (hd.mono interior_subset)
    intro x hx y hy hxy
    have hx' : x ∈ Icc (0 : ℝ) (1/2) := interior_subset hx
    have hy' : y ∈ Icc (0 : ℝ) (1/2) := interior_subset hy
    rw [(hDeriv x hx').deriv, (hDeriv y hy').deriv]
    have hd0 : 0 < 1-y^2 := by nlinarith only [hy'.1, hy'.2, mul_nonneg hy'.1 (show 0 ≤ 1/2-y by linarith [hy'.2])]
    exact div_le_div_of_nonneg_left zero_le_two hd0
      (sub_le_sub_left (pow_le_pow_left₀ hx'.1 hxy 2) 1)
  have hChord := hc.2 (show (0 : ℝ) ∈ Icc 0 (1/2) by norm_num)
    (show (1/2 : ℝ) ∈ Icc 0 (1/2) by norm_num)
    (show 0 ≤ 1-2*p by linarith) (show 0 ≤ 2*p by positivity)
    (show (1-2*p)+(2*p) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, show 2*p*(1/2) = p by ring] at hChord
  have h0 : f 0 = 0 := by simp [f]
  have hhalf : f (1/2) = Real.log 3 := by
    unfold f
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [h0, hhalf, mul_zero, zero_add] at hChord
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (3 : ℝ)), ← Real.exp_log (div_pos (by linarith : 0 < 1+p) (by linarith : 0 < 1-p)), Real.exp_le_exp]
  rw [Real.log_div (by positivity : 1+p ≠ 0) (by linarith : 1-p ≠ 0)]
  simpa [f, mul_comm] using hChord

private def geoRemainder (p z : ℝ) : ℝ := z^p + z^(-p) - 2

private lemma geo_cosh (p z : ℝ) (hz : 0 < z) :
    geoRemainder p z = 2*(Real.cosh (p*Real.log z)-1) := by
  simp only [geoRemainder, Real.cosh_eq, Real.rpow_def_of_pos hz, mul_neg]
  rw [mul_comm (Real.log z) p]
  ring

private lemma geo_concave (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1/2) :
    ConcaveOn ℝ (Ici 3) (geoRemainder p) := by
  have hFirst (z : ℝ) (hz : 0 < z) : HasDerivAt (geoRemainder p)
      (p*z^(p-1) + (-p)*z^(-p-1)) z :=
    ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).add
      (Real.hasDerivAt_rpow_const (Or.inl hz.ne'))).sub_const 2
  let g := fun z : ℝ => p*z^(p-1) + (-p)*z^(-p-1)
  have hSecond (z : ℝ) (hz : 0 < z) : HasDerivAt g
      (p*((p-1)*z^(p-1-1)) + (-p)*((-p-1)*z^(-p-1-1))) z :=
    ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul p).add
      ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).const_mul (-p))
  have heq : Set.EqOn (deriv (geoRemainder p)) g (Ioi 0) :=
    fun z hz => (hFirst z hz).deriv
  refine concaveOn_of_deriv2_nonpos' (convex_Ici _) ?_ ?_ ?_
  · exact fun z hz => (hFirst z (by linarith [mem_Ici.mp hz])).differentiableAt.differentiableWithinAt
  · intro z hz
    have hz0 : 0 < z := by linarith [mem_Ici.mp hz]
    exact ((hSecond z hz0).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Ioi_mem_nhds hz0, heq⟩)).differentiableAt.differentiableWithinAt
  · intro z hz
    have hz3 : 3 ≤ z := mem_Ici.mp hz
    have hz0 : 0 < z := by linarith
    have hDeriv := (hSecond z hz0).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, Ioi_mem_nhds hz0, heq⟩)
    change deriv (deriv (geoRemainder p)) z ≤ 0
    rw [hDeriv.deriv, show p-1-1 = (-p-1-1)+(2*p) by ring, Real.rpow_add hz0]
    have hpow := (geo_ratio p hp.le hp').trans (Real.rpow_le_rpow (by norm_num) hz3 (by positivity : 0 ≤ 2*p))
    have haux := (div_le_iff₀ (show 0 < 1-p by linarith)).mp hpow
    have hfac : (p-1)*z^(2*p) + (p+1) ≤ 0 := by nlinarith only [haux]
    calc
      _ = (p*z^(-p-1-1))*((p-1)*z^(2*p)+(p+1)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hfac

private lemma geo_cosh_bound {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ Real.log 2) :
    2*(Real.cosh y-1) ≤ (5/4)*y^2 := by
  let f := fun z : ℝ => (5/4)*z^2 - 2*(Real.cosh z-1)
  let g := fun z : ℝ => (5/2)*z - 2*Real.sinh z
  have hFirst (z : ℝ) : HasDerivAt f (g z) z := by
    have h := (((hasDerivAt_id z).pow 2).const_mul (5/4 : ℝ)).sub
      (((Real.hasDerivAt_cosh z).sub_const 1).const_mul 2)
    have hg : (5/4 : ℝ)*(2*z^(2-1)*1) - 2*Real.sinh z = g z := by simp [g]; ring
    rw [← hg]
    exact h
  have hSecond (z : ℝ) : HasDerivAt g (5/2-2*Real.cosh z) z := by
    rw [show (5/2 : ℝ) = (5/2)*1 by ring]
    exact (((hasDerivAt_id z).const_mul (5/2 : ℝ)).sub
      ((Real.hasDerivAt_sinh z).const_mul 2))
  have hd : deriv f = g := funext fun z => (hFirst z).deriv
  have hc : ConvexOn ℝ (Icc (0 : ℝ) (Real.log 2)) f := by
    apply convexOn_of_deriv2_nonneg' (convex_Icc ..)
    · exact fun z _ => (hFirst z).differentiableAt.differentiableWithinAt
    · rw [hd]
      exact fun z _ => (hSecond z).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' := hz
      change 0 ≤ deriv (deriv f) z
      rw [hd, (hSecond z).deriv]
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hc : Real.cosh z ≤ Real.cosh (Real.log 2) :=
        Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hz'.1, abs_of_nonneg hlog] using hz'.2)
      rw [Real.cosh_log (by norm_num : 0 < (2 : ℝ))] at hc
      linarith
  rcases hy.eq_or_lt with rfl | hy0
  · simp
  have h := hc.le_slope_of_hasDerivAt ⟨le_rfl, hy.trans hy'⟩ ⟨hy, hy'⟩ hy0 (hFirst 0)
  simp [g, slope_def_field, f, le_div_iff₀ hy0] at h
  linarith

private lemma geo_scalar {I : Type*} [Fintype I] (w x : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hx : ∀ i, 0 < x i) :
    let m := fun r : ℝ => ∑ i, w i * (x i) ^ r
    let ν := m (1/2) + m (-1/2) + 1
    3 ≤ ν ∧ ∀ d : ℝ, 0 < d → d < Real.log 3 / (4*Real.log ν) →
      Real.logb 2 (m d) / d ≤ (∑ i, w i * Real.logb 2 (x i)) + 4*d*(Real.logb 2 ν)^2 := by
  let m := fun r : ℝ => ∑ i, w i * (x i) ^ r
  let z := fun i => (x i)^(1/2 : ℝ) + (x i)^(-1/2 : ℝ) + 1
  let ν := m (1/2) + m (-1/2) + 1
  change 3 ≤ ν ∧ _
  have hz (i : I) : 3 ≤ z i := by
    have hc := Real.one_le_cosh (Real.log (x i)/2)
    unfold z
    rw [Real.rpow_def_of_pos (hx i), Real.rpow_def_of_pos (hx i)]
    rw [Real.cosh_eq] at hc
    rw [show Real.log (x i)*(1/2) = Real.log (x i)/2 by ring,
      show Real.log (x i)*(-1/2) = -(Real.log (x i)/2) by ring]
    linarith
  have hν : ∑ i, w i * z i = ν := by
    simp only [z, m, ν, mul_add, Finset.sum_add_distrib, mul_one, hsum]
  have hν3 : 3 ≤ ν := by
    rw [← hν]
    calc
      3 = ∑ i, w i * 3 := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (hw i)
  refine ⟨hν3, ?_⟩
  intro d hd hd_max
  change Real.logb 2 (m d) / d ≤ (∑ i, w i * Real.logb 2 (x i)) + 4*d*(Real.logb 2 ν)^2
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV : 0 < Real.log ν := Real.log_pos (by linarith)
  have hlog3 := Real.log_le_log (by norm_num : 0 < (3 : ℝ)) hν3
  change d < Real.log 3 / (4*Real.log ν) at hd_max
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 4*Real.log ν)).mp hd_max
  have h2d : 2*d ≤ 1/2 := by
    by_contra! h
    have hpos := mul_pos (show 0 < 4*d-1 by linarith) hV
    nlinarith only [hsmall, hlog3, hpos]
  have hy : 0 ≤ 2*d*Real.log ν := by positivity
  have hy' : 2*d*Real.log ν ≤ Real.log 2 := by
    have h3 := Real.log_le_log (by norm_num : 0 < (3 : ℝ)) (show (3 : ℝ) ≤ 2^2 by norm_num)
    rw [Real.log_pow] at h3
    norm_num at h3
    nlinarith only [h3, hsmall]
  have hpoint (i : I) : (x i)^d - 1 - d * Real.log (x i) ≤ geoRemainder (2*d) (z i) := by
    have hz0 : 0 < z i := by linarith [hz i]
    have hp : (x i)^(1/2 : ℝ) ≤ z i := by
      dsimp [z]
      linarith [Real.rpow_pos_of_pos (hx i) (-1/2 : ℝ)]
    have hn : (x i)^(-1/2 : ℝ) ≤ z i := by
      dsimp [z]
      linarith [Real.rpow_pos_of_pos (hx i) (1/2 : ℝ)]
    have hp' := Real.log_le_log (Real.rpow_pos_of_pos (hx i) _) hp
    have hn' := Real.log_le_log (Real.rpow_pos_of_pos (hx i) _) hn
    rw [Real.log_rpow (hx i)] at hp' hn'
    have ha : |d*Real.log (x i)| ≤ 2*d*Real.log (z i) := by
      apply abs_le.mpr
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hn' hd.le]
      · nlinarith only [mul_le_mul_of_nonneg_left hp' hd.le]
    have hval : 0 ≤ 2*d*Real.log (z i) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hz i]))
    have hcos : Real.cosh (d*Real.log (x i)) ≤ Real.cosh (2*d*Real.log (z i)) :=
      Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg hval])
    have hg := Real.add_one_le_exp (-(d*Real.log (x i)))
    rw [Real.cosh_eq] at hcos
    rw [Real.cosh_eq (x := 2*d*Real.log (z i))] at hcos
    rw [geo_cosh _ _ hz0, Real.cosh_eq, Real.rpow_def_of_pos (hx i), mul_comm (Real.log (x i)) d]
    linarith only [hg, hcos]
  have hMpos : 0 < m d := by
    obtain ⟨i, hi, hwi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w) (by rw [hsum]; norm_num)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (Real.rpow_nonneg (hx j).le _))
      ⟨i, hi, mul_pos (lt_of_le_of_ne (hw i) hwi.symm) (Real.rpow_pos_of_pos (hx i) _)⟩
  have hJ := (geo_concave (2*d) (by positivity) h2d).le_map_sum
    (t := Finset.univ) (p := z) (fun i _ => hw i) hsum (fun i _ => hz i)
  simp only [smul_eq_mul, hν] at hJ
  have hdiff := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (hpoint i) (hw i))
  simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hsum, ← mul_assoc] at hdiff
  have hcomm : (∑ i, w i * d * Real.log (x i)) = d * ∑ i, w i * Real.log (x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hcomm] at hdiff
  have hquad : m d - 1 - d * (∑ i, w i * Real.log (x i)) ≤ (5/4)*(2*d*Real.log ν)^2 := by
    refine (hdiff.trans hJ).trans ?_
    rw [geo_cosh _ _ (by linarith : 0 < ν)]
    exact geo_cosh_bound hy hy'
  have hcoeff : (5/4 : ℝ) ≤ 1 / Real.log 2 := by
    apply (le_div_iff₀ hL).mpr
    linarith only [Real.log_two_lt_d9]
  have hlog := Real.log_le_sub_one_of_pos hMpos
  simp only [Real.logb, ← Finset.sum_div, ← mul_div_assoc]
  rw [div_div, mul_comm (Real.log 2) d]
  apply (div_le_iff₀ (mul_pos hd hL)).mpr
  calc
    Real.log (m d) ≤ m d - 1 := hlog
    _ ≤ d * (∑ i, w i * Real.log (x i)) + (5/4)*(2*d*Real.log ν)^2 := by
      change m d - 1 - d * (∑ i, w i * Real.log (x i)) ≤ _ at hquad
      linarith only [hquad]
    _ ≤ d * (∑ i, w i * Real.log (x i)) + (1 / Real.log 2)*(2*d*Real.log ν)^2 := by gcongr
    _ = _ := by field_simp; ring

/- Spectral moments of the regularized matrix pair. -/

section MatrixLemmas

variable {I : Type} [Fintype I] [DecidableEq I]

private lemma geo_cfc_cont {A : Matrix I I ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [hA.spectrum_real_eq_range_eigenvalues]
  exact (finite_range _).continuousOn _

private lemma geo_cfc_mul {A : Matrix I I ℂ} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    cfc f A * cfc g A = cfc (fun x => f x * g x) A :=
  (cfc_mul f g A (geo_cfc_cont hA _) (geo_cfc_cont hA _)).symm

private lemma geo_cfc_psd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (cfc f A).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply cfc_nonneg
  rw [hA.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact hf i

private lemma geo_cfc_pd (A : Matrix I I ℂ) (hA : A.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, 0 < f (hA.eigenvalues i)) : (cfc f A).PosDef := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply (Unitary.isUnit_coe (U := hA.eigenvectorUnitary)).posDef_star_right_conjugate_iff.mpr
  apply Matrix.PosDef.diagonal
  intro i
  exact Complex.zero_lt_real.mpr (hf i)

/-- Finite spectra allow one interpolating polynomial on both spectra. -/
private lemma geo_cfc_intertwine {A B L : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : A * L = L * B) (f : ℝ → ℝ) : cfc f A * L = L * cfc f B := by
  let s := Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues
  let q := Lagrange.interpolate s id f
  have hq {x : ℝ} (hx : x ∈ s) : f x = q.eval x :=
    (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx).symm
  have h₁ : cfc f A = Polynomial.aeval A q := by
    rw [← cfc_polynomial q A hA.isSelfAdjoint]
    apply cfc_congr
    rw [hA.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hq (by simp [s])
  have h₂ : cfc f B = Polynomial.aeval B q := by
    rw [← cfc_polynomial q B hB.isSelfAdjoint]
    apply cfc_congr
    rw [hB.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hq (by simp [s])
  rw [h₁, h₂]
  have hp (n : ℕ) : A^n * L = L * B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc]
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc,
      one_mul, Algebra.mul_smul_comm, hp]

private def geoRoot (A : Matrix I I ℂ) : Matrix I I ℂ := cfc Real.sqrt A
private def geoKerProj (A : Matrix I I ℂ) : Matrix I I ℂ := cfc (fun x : ℝ => if x = 0 then 1 else 0) A

private lemma geo_root_psd {A : Matrix I I ℂ} (hA : A.PosSemidef) : (geoRoot A).PosSemidef :=
  geo_cfc_psd A hA.isHermitian _ fun _ => Real.sqrt_nonneg _

private lemma geo_root_sq {A : Matrix I I ℂ} (hA : A.PosSemidef) : geoRoot A * geoRoot A = A := by
  unfold geoRoot
  rw [geo_cfc_mul hA.isHermitian]
  nth_rw 2 [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
  apply cfc_congr
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)

private lemma geo_root_eq {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    geoRoot A = supportPower A (1/2) := by
  unfold geoRoot supportPower
  apply cfc_congr
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  dsimp only
  split_ifs with h
  · simp [h]
  · exact Real.sqrt_eq_rpow _

private lemma geo_ker_psd {A : Matrix I I ℂ} (hA : A.IsHermitian) : (geoKerProj A).PosSemidef :=
  geo_cfc_psd A hA _ fun _ => by split <;> norm_num

private lemma geo_ker_sq {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    geoKerProj A * geoKerProj A = geoKerProj A := by
  unfold geoKerProj
  rw [geo_cfc_mul hA]
  apply cfc_congr
  intro x _
  dsimp only
  split_ifs <;> norm_num

private lemma geo_ker_le_one {A : Matrix I I ℂ} (hA : A.IsHermitian) : geoKerProj A ≤ 1 := by
  unfold geoKerProj
  apply (cfc_le_one_iff _ A (geo_cfc_cont hA _) hA.isSelfAdjoint).mpr
  intro x hx
  split <;> norm_num

private lemma geo_mul_ker {A : Matrix I I ℂ} (hA : A.IsHermitian) : A * geoKerProj A = 0 := by
  calc
    _ = cfc (fun x : ℝ => x * (if x = 0 then 1 else 0)) A := by
      rw [← geo_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    _ = 0 := by
      rw [← cfc_const_zero ℝ A]
      exact cfc_congr fun x _ => by split <;> simp_all

private lemma geo_root_mul_ker {A : Matrix I I ℂ} (hA : A.IsHermitian) :
    geoRoot A * geoKerProj A = 0 := by
  rw [geoRoot, geoKerProj, geo_cfc_mul hA, ← cfc_const_zero ℝ A]
  exact cfc_congr fun x _ => by split <;> simp_all

private lemma geo_ker_mul_root {A : Matrix I I ℂ} (hA : A.PosSemidef) :
    geoKerProj A * geoRoot A = 0 := by
  simpa [Matrix.conjTranspose_mul, (geo_root_psd hA).isHermitian.eq,
    (geo_ker_psd hA.isHermitian).isHermitian.eq] using
    congrArg Matrix.conjTranspose (geo_root_mul_ker hA.isHermitian)

private lemma geo_ker_fixed {A : Matrix I I ℂ} (hA : A.IsHermitian) {v : I → ℂ} (hv : A *ᵥ v = 0) :
    geoKerProj A *ᵥ v = v := by
  have hsplit : supportPower A (-1) * A + geoKerProj A = 1 := by
    have hmul : supportPower A (-1) * A = cfc (fun x : ℝ => (if x = 0 then 0 else x^(-1 : ℝ)) * x) A := by
      rw [← geo_cfc_mul hA, cfc_id' ℝ A hA.isSelfAdjoint]
      rfl
    rw [hmul, geoKerProj, ← cfc_add A _ _ (geo_cfc_cont hA _) (geo_cfc_cont hA _),
      ← cfc_const_one ℝ A]
    apply cfc_congr
    intro x _
    dsimp only
    split_ifs with hx
    · simp [hx]
    · rw [Real.rpow_neg_one, inv_mul_cancel₀ hx, add_zero]
  have hv' := congrArg (fun M : Matrix I I ℂ => M *ᵥ v) hsplit
  simpa [add_mulVec, ← mulVec_mulVec, hv] using hv'

private lemma geo_support_iff {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) :
    SupportIncluded ρ σ ↔ geoKerProj σ * geoRoot ρ = 0 := by
  have hr := (geo_root_psd hρ).isHermitian.eq
  have hk := (geo_ker_psd hσ).isHermitian.eq
  have hker : LinearMap.ker ρ.mulVecLin = LinearMap.ker (geoRoot ρ).mulVecLin := by
    have hh := Matrix.ker_mulVecLin_conjTranspose_mul_self (geoRoot ρ)
    rwa [hr, geo_root_sq hρ] at hh
  have hflip : geoKerProj σ * geoRoot ρ = 0 ↔ geoRoot ρ * geoKerProj σ = 0 := by
    constructor <;> intro h <;> simpa [Matrix.conjTranspose_mul, hr, hk] using congrArg Matrix.conjTranspose h
  rw [hflip]
  unfold SupportIncluded
  rw [hker]
  change (∀ v : I → ℂ, v ∈ LinearMap.ker σ.mulVecLin →
    v ∈ LinearMap.ker (geoRoot ρ).mulVecLin) ↔ _
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact h _ (by rw [Matrix.mulVec_mulVec, geo_mul_ker hσ, Matrix.zero_mulVec])
  · intro h v hv
    rw [← geo_ker_fixed hσ hv, Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

private lemma geo_aug_pd {ρ C : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hC : C.PosDef) :
    (geoRoot ρ * C * geoRoot ρ + geoKerProj ρ).PosDef := by
  let R := geoRoot ρ
  let K := geoKerProj ρ
  have hR : R.IsHermitian := (geo_root_psd hρ).isHermitian
  have hK : K.PosSemidef := geo_ker_psd hρ.isHermitian
  have hX : (R * C * R).PosSemidef := by
    simpa only [hR.eq] using hC.posSemidef.conjTranspose_mul_mul_same R
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨(hX.add hK).isHermitian, ?_⟩
  intro v hv
  rw [Matrix.add_mulVec, dotProduct_add]
  have hq : star v ⬝ᵥ (R * C * R) *ᵥ v = star (R *ᵥ v) ⬝ᵥ C *ᵥ (R *ᵥ v) := by
    simp only [← Matrix.mulVec_mulVec, Matrix.star_mulVec, dotProduct_mulVec, hR.eq]
  rw [hq]
  by_cases h : R *ᵥ v = 0
  · have hρv : ρ *ᵥ v = 0 := by
      rw [← geo_root_sq hρ, ← Matrix.mulVec_mulVec]
      simp [show geoRoot ρ *ᵥ v = 0 from h]
    rw [geo_ker_fixed hρ.isHermitian hρv, h]
    simpa using (dotProduct_star_self_pos_iff.mpr hv)
  · exact add_pos_of_pos_of_nonneg (hC.dotProduct_mulVec_pos h) (hK.dotProduct_mulVec_nonneg v)

private def geoWeight {B : Matrix I I ℂ} (hB : B.IsHermitian) (ρ : Matrix I I ℂ) (i : I) : ℝ :=
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  (Uᴴ * ρ * U) i i |>.re

private lemma geo_weight_nonneg {B ρ : Matrix I I ℂ} (hB : B.IsHermitian)
    (hρ : ρ.PosSemidef) (i : I) : 0 ≤ geoWeight hB ρ i :=
  (Complex.nonneg_iff.mp (hρ.conjTranspose_mul_mul_same
    (hB.eigenvectorUnitary : Matrix I I ℂ)).diag_nonneg).1

private lemma geo_trace_cfc {B : Matrix I I ℂ} (hB : B.IsHermitian)
    (ρ : Matrix I I ℂ) (f : ℝ → ℝ) :
    (ρ * cfc f B).trace.re = ∑ i, geoWeight hB ρ i * f (hB.eigenvalues i) := by
  rw [hB.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ))
  change (ρ * (U * D * Uᴴ)).trace.re = _
  have heq : ρ * (U * D * Uᴴ) = (ρ * U * D) * Uᴴ := by simp only [mul_assoc]
  rw [heq, Matrix.trace_mul_comm (ρ * U * D) Uᴴ,
    show Uᴴ * (ρ * U * D) = (Uᴴ * ρ * U) * D by simp only [mul_assoc]]
  simp only [Matrix.trace, Matrix.diag, D, Matrix.mul_diagonal, geoWeight, U]
  simp [Complex.mul_re]

private lemma geo_weights_sum {B ρ : Matrix I I ℂ} (hB : B.IsHermitian)
    (hρ : IsDensityMatrix ρ) : ∑ i, geoWeight hB ρ i = 1 := by
  have h := geo_trace_cfc hB ρ (fun _ => 1)
  rw [cfc_const_one ℝ B, mul_one, hρ.2] at h
  simpa using h.symm

private lemma geo_moment_pos {B ρ : Matrix I I ℂ} (hB : B.PosDef) (hρ : IsDensityMatrix ρ)
    (r : ℝ) : 0 < (ρ * cfc (fun x : ℝ => x^r) B).trace.re := by
  rw [geo_trace_cfc hB.isHermitian]
  obtain ⟨i, hi, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := geoWeight hB.isHermitian ρ) (by rw [geo_weights_sum hB.isHermitian hρ]; norm_num)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (geo_weight_nonneg hB.isHermitian hρ.1 j)
      (Real.rpow_nonneg (hB.eigenvalues_pos j).le _))
    ⟨i, hi, mul_pos (lt_of_le_of_ne (geo_weight_nonneg hB.isHermitian hρ.1 i) hw.symm)
      (Real.rpow_pos_of_pos (hB.eigenvalues_pos i) _)⟩

private def geoInvShift (σ : Matrix I I ℂ) (e : ℝ) : Matrix I I ℂ :=
  cfc (fun x : ℝ => (x+e)⁻¹) σ

private def geoAug (ρ C : Matrix I I ℂ) : Matrix I I ℂ :=
  geoRoot ρ * C * geoRoot ρ + geoKerProj ρ

private lemma geo_invShift_pd {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 < e) :
    (geoInvShift σ e).PosDef :=
  geo_cfc_pd _ hσ.isHermitian _ fun i => inv_pos.mpr (add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he)

private lemma geo_shift_cfc {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) (e : ℝ) :
    cfc (fun x : ℝ => x+e) σ = σ + (e : ℂ) • 1 := by
  rw [cfc_add_const e (fun x : ℝ => x) σ, cfc_id' ℝ σ hσ.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The power in the regularized definition is computed on the fixed eigenbasis of σ. -/
private lemma geo_shift_power {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) (e t : ℝ) :
    supportPower (σ + (e : ℂ) • 1) t =
      cfc (fun x : ℝ => if x+e = 0 then 0 else (x+e)^t) σ := by
  rw [← geo_shift_cfc hσ.isHermitian e, supportPower]
  symm
  apply cfc_comp' (fun x : ℝ => if x = 0 then 0 else Real.rpow x t) (fun x : ℝ => x+e) σ
    _ (geo_cfc_cont hσ.isHermitian _) hσ.isHermitian.isSelfAdjoint
  rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
  exact ((finite_range _).image _).continuousOn _

private lemma geo_shift_sq {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 < e) :
    let T := σ + (e : ℂ) • 1
    let S := supportPower T (-1/2)
    S.IsHermitian ∧ S*S = geoInvShift σ e ∧ S*T*S = 1 := by
  let T := σ + (e : ℂ) • 1
  let S := supportPower T (-1/2)
  change S.IsHermitian ∧ S*S = geoInvShift σ e ∧ S*T*S = 1
  let f := fun x : ℝ => if x+e = 0 then 0 else (x+e)^(-1/2 : ℝ)
  have hS : S = cfc f σ := geo_shift_power hσ e (-1/2)
  have hT : T = cfc (fun x : ℝ => x+e) σ := (geo_shift_cfc hσ.isHermitian e).symm
  have hspec : ∀ x ∈ spectrum ℝ σ, 0 < x+e := by
    rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he
  have hsquare (x : ℝ) (hx : 0 < x+e) : f x * f x = (x+e)⁻¹ := by
    rw [show f x = (x+e)^(-1/2 : ℝ) by simp [f, hx.ne'], ← Real.rpow_add hx,
      show (-1/2 : ℝ) + (-1/2) = -1 by norm_num, Real.rpow_neg_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    exact (geo_cfc_psd σ hσ.isHermitian f (fun i => by
      have hpos := add_pos_of_nonneg_of_pos (hσ.eigenvalues_nonneg i) he
      simpa only [f, if_neg hpos.ne'] using (Real.rpow_nonneg hpos.le (-1/2 : ℝ)))).isHermitian
  · rw [hS, geo_cfc_mul hσ.isHermitian, geoInvShift]
    exact cfc_congr fun x hx => hsquare x (hspec x hx)
  · rw [hS, hT, geo_cfc_mul hσ.isHermitian, geo_cfc_mul hσ.isHermitian,
      ← cfc_const_one ℝ σ]
    apply cfc_congr
    intro x hx
    change f x * (x+e) * f x = 1
    rw [mul_right_comm, hsquare x (hspec x hx), inv_mul_cancel₀ (hspec x hx).ne']

/-- The regularized trace is a spectral moment weighted by the state. -/
private lemma geo_trace_regular {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {e : ℝ} (he : 0 < e) (r : ℝ) :
    let T := σ + (e : ℂ) • 1
    let S := supportPower T (-1/2)
    (T * supportPower (S * ρ * S) (1+r)).trace.re =
      (ρ * cfc (fun x : ℝ => x^r) (geoAug ρ (geoInvShift σ e))).trace.re := by
  let T := σ + (e : ℂ) • 1
  let S := supportPower T (-1/2)
  let R := geoRoot ρ
  let K := geoKerProj ρ
  let B := geoAug ρ (geoInvShift σ e)
  let A := S * R
  let Y := S * ρ * S
  change (T * supportPower Y (1+r)).trace.re = (ρ * cfc (fun x : ℝ => x^r) B).trace.re
  obtain ⟨hS, hSq, hSTS⟩ := geo_shift_sq hσ he
  change S.IsHermitian at hS
  change S*S = _ at hSq
  change S*T*S = 1 at hSTS
  have hR : Rᴴ = R := (geo_root_psd hρ).isHermitian.eq
  have hRR : R * R = ρ := geo_root_sq hρ
  have hA : Aᴴ = R * S := by simp [A, Matrix.conjTranspose_mul, hS.eq, hR]
  have hY : Y = A*Aᴴ := by rw [hA]; simp only [Y, A, ← hRR, mul_assoc]
  have hB : B = Aᴴ*A + K := by
    rw [hA]; dsimp [A, B, K, geoAug]; rw [← hSq]; simp only [R, mul_assoc]
  have hTY : Aᴴ*T*A = ρ := by
    rw [hA, ← hRR]; dsimp [A]
    calc
      R * S * T * (S * R) = R * (S * T * S) * R := by simp only [mul_assoc]
      _ = _ := by rw [hSTS, mul_one]
  have hAY : Aᴴ * Y = B * Aᴴ := by
    rw [hY, hB, add_mul, hA, ← mul_assoc K, geo_ker_mul_root hρ, zero_mul, add_zero]
    simp only [mul_assoc]
  have hY' : Y.IsHermitian := hY ▸ (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have hB' : B.IsHermitian := (geo_aug_pd hρ (geo_invShift_pd hσ he)).isHermitian
  let g := fun x : ℝ => x^r
  have hpow : supportPower Y (1+r) = Y * cfc g Y := by
    unfold supportPower
    calc
      _ = cfc (fun x : ℝ => x * g x) Y := by
        apply cfc_congr
        rw [hY'.spectrum_real_eq_range_eigenvalues]
        have hYpsd : Y.PosSemidef := hY ▸ Matrix.posSemidef_self_mul_conjTranspose A
        rintro _ ⟨i, rfl⟩
        have hnon := hYpsd.eigenvalues_nonneg i
        rcases hnon.eq_or_lt with hzero | hpos
        · simp [← hzero]
        · simp only [if_neg hpos.ne', g]
          change (hY'.eigenvalues i) ^ (1+r : ℝ) = _
          rw [Real.rpow_add hpos, Real.rpow_one]
      _ = _ := by rw [← geo_cfc_mul hY', cfc_id' ℝ Y hY'.isSelfAdjoint]
  have hinter := geo_cfc_intertwine hB' hY' hAY.symm g
  rw [hpow, show Y * cfc g Y = A * (Aᴴ * cfc g Y) by rw [hY, mul_assoc], ← hinter]
  congr 1
  calc
    _ = (T * A * cfc g B * Aᴴ).trace := by simp only [mul_assoc]
    _ = (Aᴴ * (T * A * cfc g B)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by rw [← mul_assoc, ← mul_assoc, hTY]

private def geoInvSupported (σ : Matrix I I ℂ) (e : ℝ) : Matrix I I ℂ :=
  cfc (fun x : ℝ => if x = 0 then 1 else (x+e)⁻¹) σ

private lemma geo_invSupported_pd {σ : Matrix I I ℂ} (hσ : σ.PosSemidef) {e : ℝ} (he : 0 ≤ e) :
    (geoInvSupported σ e).PosDef := by
  refine geo_cfc_pd _ hσ.isHermitian _ fun i => ?_
  split_ifs with hi
  · exact zero_lt_one
  · exact inv_pos.mpr (add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (hσ.eigenvalues_nonneg i) (Ne.symm hi)) he)

private lemma geo_invSupported_lim {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) :
    ContinuousAt (geoInvSupported σ) 0 := by
  change ContinuousAt (fun e : ℝ => cfc (fun x : ℝ => if x = 0 then 1 else (x+e)⁻¹) σ) 0
  simp only [hσ.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  apply ContinuousAt.mul (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
  apply Continuous.continuousAt (continuous_id.matrix_diagonal) |>.comp
  apply continuousAt_pi.mpr
  intro i
  change ContinuousAt (fun e : ℝ => ((if hσ.eigenvalues i = 0 then 1 else
    (hσ.eigenvalues i+e)⁻¹ : ℝ) : ℂ)) 0
  by_cases hi : hσ.eigenvalues i = 0
  · simpa [hi] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℂ)) 0)
  · simp only [hi, if_false]
    apply Complex.continuous_ofReal.continuousAt.comp
    exact (continuousAt_const.add continuousAt_id).inv₀ (by simpa using hi)

private lemma geo_inv_shift_eq {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) (e : ℝ) :
    geoInvShift σ e = geoInvSupported σ e + (e⁻¹-1) • geoKerProj σ := by
  unfold geoInvShift geoInvSupported geoKerProj
  rw [← cfc_const_mul _ _ σ (geo_cfc_cont hσ _), ← cfc_add σ _ _ (geo_cfc_cont hσ _) (geo_cfc_cont hσ _)]
  · apply cfc_congr
    intro x _
    dsimp only
    split_ifs with hx
    · simp [hx]
    · ring

private lemma geo_inv_at_zero {σ : Matrix I I ℂ} (hσ : σ.IsHermitian) :
    geoInvSupported σ 0 = supportPower σ (-1) + geoKerProj σ := by
  rw [geoInvSupported, supportPower, geoKerProj,
    ← cfc_add σ _ _ (geo_cfc_cont hσ _) (geo_cfc_cont hσ _)]
  apply cfc_congr
  intro x _
  dsimp only
  split_ifs <;> simp [Real.rpow_neg_one]

/-- Under support inclusion the singular inverse term vanishes between the square roots. -/
private lemma geo_aug_lim {ρ σ : Matrix I I ℂ} (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian)
    (hincl : SupportIncluded ρ σ) :
    Tendsto (fun e => geoAug ρ (geoInvShift σ e)) (𝓝[>] (0 : ℝ))
      (𝓝 (geoAug ρ (geoInvSupported σ 0))) := by
  have heq := (geo_support_iff hρ hσ).mp hincl
  have hcont : ContinuousAt (fun e => geoAug ρ (geoInvSupported σ e)) 0 :=
    ((continuousAt_const.mul (geo_invSupported_lim hσ)).mul continuousAt_const).add continuousAt_const
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  exact Eventually.of_forall fun e => by
    simp only [geoAug, geo_inv_shift_eq hσ e, mul_add, add_mul,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc, heq, mul_zero, smul_zero, add_zero]

private lemma geo_cfc_lim {B : ℝ → Matrix I I ℂ} {B₀ : Matrix I I ℂ}
    (hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 B₀)) (hp₀ : B₀.PosDef)
    (hp : ∀ᶠ e in 𝓝[>] (0 : ℝ), (B e).PosDef) (r : ℝ) :
    Tendsto (fun e => cfc (fun x : ℝ => x^r) (B e)) (𝓝[>] (0 : ℝ))
      (𝓝 (cfc (fun x : ℝ => x^r) B₀)) := by
  have hsp : spectrum ℝ B₀ ⊆ Ioi 0 := by
    rw [hp₀.isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    exact hp₀.eigenvalues_pos i
  obtain ⟨K, hK, hK₁, hK₂⟩ := exists_compact_between (spectrum.isCompact B₀) isOpen_Ioi hsp
  have hN := (upperHemicontinuous_spectrum ℝ (Matrix I I ℂ)).upperHemicontinuousAt B₀
    (interior K) (mem_nhdsSet_iff_forall.mpr fun _ hx => isOpen_interior.mem_nhds (hK₁ hx))
  exact hB.cfc hK _ ((hB.eventually hN).mono fun _ he => (subset_of_mem_nhdsSet he).trans interior_subset)
    (hp.mono fun _ he => he.isHermitian.isSelfAdjoint) (hK₁.trans interior_subset)
    hp₀.isHermitian.isSelfAdjoint (fun x hx =>
      (Real.continuousAt_rpow_const x r (Or.inl (show 0 < x from hK₂ hx).ne')).continuousWithinAt)

omit [DecidableEq I] in
private lemma geo_trace_cont : Continuous (fun A : Matrix I I ℂ => A.trace.re) := by
  unfold Matrix.trace Matrix.diag
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_apply_apply i i)

private lemma geo_logExt_coe {x : ℝ} (hx : 0 < x) :
    logExt (x : EReal) = (Real.logb 2 x : EReal) := by
  simp [logExt, not_le.mpr hx]

private def geoMoment (ρ B : Matrix I I ℂ) (r : ℝ) : ℝ :=
  (ρ * cfc (fun x : ℝ => x^r) B).trace.re

private lemma geoD_of_limit [Nonempty I] {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : σ.PosSemidef) (r : ℝ) {a : EReal}
    (hlim : Tendsto (fun e => ((Real.logb 2 (geoMoment ρ (geoAug ρ (geoInvShift σ e)) r) / r : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 a)) : geometricD (1+r) ρ σ = a := by
  unfold geometricD
  refine (hlim.congr' ?_).liminf_eq
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he
  have htrace := geo_trace_regular hρ.1 hσ he r
  dsimp only at htrace ⊢
  have hm : 0 < geoMoment ρ (geoAug ρ (geoInvShift σ e)) r :=
    geo_moment_pos (geo_aug_pd hρ.1 (geo_invShift_pd hσ he)) hρ r
  rw [show 1+r-1 = r by ring, htrace]
  change _ = _ * logExt (geoMoment ρ (geoAug ρ (geoInvShift σ e)) r : EReal)
  rw [geo_logExt_coe hm, ← EReal.coe_mul]
  congr 1
  ring

private lemma geoD_support [Nonempty I] {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : σ.PosSemidef) (hincl : SupportIncluded ρ σ) (r : ℝ) :
    let B := geoAug ρ (geoInvSupported σ 0)
    geometricD (1+r) ρ σ = ((Real.logb 2 (geoMoment ρ B r) / r : ℝ) : EReal) := by
  let B := geoAug ρ (geoInvSupported σ 0)
  have hB : B.PosDef := geo_aug_pd hρ.1 (geo_invSupported_pd hσ le_rfl)
  have hP : ∀ᶠ e in 𝓝[>] (0 : ℝ), (geoAug ρ (geoInvShift σ e)).PosDef := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with _ he
    exact geo_aug_pd hρ.1 (geo_invShift_pd hσ he)
  have hL := geo_cfc_lim (geo_aug_lim hρ.1 hσ.isHermitian hincl) hB hP r
  have hM : Tendsto (fun e => geoMoment ρ (geoAug ρ (geoInvShift σ e)) r)
      (𝓝[>] (0 : ℝ)) (𝓝 (geoMoment ρ B r)) :=
    geo_trace_cont.continuousAt.tendsto.comp (tendsto_const_nhds.mul hL)
  have hPos := geo_moment_pos hB hρ r
  exact geoD_of_limit hρ hσ r (EReal.tendsto_coe.mpr
    (((Real.continuousAt_logb (b := 2) hPos.ne').tendsto.comp hM).div_const r))

private lemma geo_bs_support {ρ σ : Matrix I I ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hincl : SupportIncluded ρ σ) :
    let B := geoAug ρ (geoInvSupported σ 0)
    bsD ρ σ = ((ρ * cfc (Real.logb 2) B).trace.re : EReal) := by
  let R := geoRoot ρ
  let K := geoKerProj ρ
  let P := 1-K
  let X := R * supportPower σ (-1) * R
  let B := geoAug ρ (geoInvSupported σ 0)
  have hR : Rᴴ = R := (geo_root_psd hρ).isHermitian.eq
  have hXR : X.IsHermitian := by
    have hC : (supportPower σ (-1)).PosSemidef := by
      apply geo_cfc_psd _ hσ.isHermitian
      intro i
      change 0 ≤ (if hσ.isHermitian.eigenvalues i = 0 then 0 else (hσ.isHermitian.eigenvalues i)^(-1 : ℝ))
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (hσ.eigenvalues_nonneg i) _
    exact (by simpa only [hR] using (hC.conjTranspose_mul_mul_same R).isHermitian)
  have hB : B.PosDef := geo_aug_pd hρ (geo_invSupported_pd hσ le_rfl)
  have hBX : B = X + K := by
    simp only [B, geoAug, geo_inv_at_zero hσ.isHermitian, mul_add, add_mul,
      mul_assoc, (geo_support_iff hρ hσ.isHermitian).mp hincl, mul_zero, add_zero, X, R, K]
  have hKmul : K*K = K := geo_ker_sq hρ.isHermitian
  have hXP : X * P = P * B := by
    have hXK : X*K = 0 := by simp only [X, mul_assoc, R, K, geo_root_mul_ker hρ.isHermitian, mul_zero]
    have hKX : K*X = 0 := by simp only [X, ← mul_assoc, R, K, geo_ker_mul_root hρ, zero_mul]
    simp only [P, hBX, mul_sub, sub_mul, mul_add, one_mul, mul_one, hXK, hKX, hKmul, sub_zero, sub_self, add_zero]
  have hPρ : P*ρ = ρ := by
    rw [show ρ = R*R from (geo_root_sq hρ).symm]
    simp only [P, sub_mul, one_mul, ← mul_assoc, R, K, geo_ker_mul_root hρ, sub_zero]
  have hρP : ρ*P = ρ := by
    rw [show ρ = R*R from (geo_root_sq hρ).symm]
    simp only [P, mul_sub, mul_one, mul_assoc, R, K, geo_root_mul_ker hρ.isHermitian, mul_zero, sub_zero]
  have hInt := geo_cfc_intertwine hXR hB.isHermitian hXP (Real.logb 2)
  change bsD ρ σ = _
  rw [bsD, if_pos hincl, ← geo_root_eq hρ]
  change ((ρ * cfc (Real.logb 2) X).trace.re : EReal) = _
  congr 2
  calc
    _ = ((P*ρ)*cfc (Real.logb 2) X).trace := by rw [hPρ]
    _ = (ρ * cfc (Real.logb 2) X * P).trace := (Matrix.trace_mul_cycle _ _ _).symm
    _ = (ρ * (P * cfc (Real.logb 2) B)).trace := by rw [mul_assoc, hInt]
    _ = _ := by rw [← mul_assoc, hρP]

private lemma geo_root_eq_sqrt {A : Matrix I I ℂ} (hA : A.PosSemidef) : geoRoot A = CFC.sqrt A := by
  rw [geoRoot, CFC.sqrt_eq_real_sqrt A hA.nonneg,
    cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]

private lemma geo_trace_prod_nonneg {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  calc
    0 ≤ ∑ i, geoWeight hB.isHermitian A i * hB.isHermitian.eigenvalues i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (geo_weight_nonneg hB.isHermitian hA i) (hB.eigenvalues_nonneg i)
    _ = (A * cfc (fun x : ℝ => x) B).trace.re := (geo_trace_cfc hB.isHermitian A (fun x : ℝ => x)).symm
    _ = _ := by rw [cfc_id' ℝ B hB.isHermitian.isSelfAdjoint]

private lemma geo_trace_root_self_pos {N : Matrix I I ℂ} (hN : N.PosSemidef) (hn : N ≠ 0) :
    0 < (N*geoRoot N).trace.re := by
  have h : N*geoRoot N = cfc (fun x : ℝ => x * Real.sqrt x) N := by
    rw [← geo_cfc_mul hN.isHermitian, cfc_id' ℝ N hN.isHermitian.isSelfAdjoint, geoRoot]
  have hp : (N * geoRoot N).PosSemidef := by
    rw [h]
    exact geo_cfc_psd _ hN.isHermitian _ fun i => mul_nonneg (hN.eigenvalues_nonneg i) (Real.sqrt_nonneg _)
  have hne : N * geoRoot N ≠ 0 := by
    rw [h, ← cfc_const_zero ℝ N]
    intro h0
    have hz := eqOn_of_cfc_eq_cfc h0 (geo_cfc_cont hN.isHermitian _) (geo_cfc_cont hN.isHermitian _)
      hN.isHermitian.isSelfAdjoint
    apply hn
    apply hN.isHermitian.eigenvalues_eq_zero_iff.mp
    funext i
    have hh := hz (hN.isHermitian.eigenvalues_mem_spectrum_real i)
    by_contra! hne
    exact (mul_pos (lt_of_le_of_ne (hN.eigenvalues_nonneg i) (Ne.symm hne))
      (Real.sqrt_pos_of_pos (lt_of_le_of_ne (hN.eigenvalues_nonneg i) (Ne.symm hne)))).ne' hh
  exact (Complex.pos_iff.mp (lt_of_le_of_ne hp.trace_nonneg
    (Ne.symm (hp.trace_eq_zero_iff.not.mpr hne)))).1

private lemma geo_root_scale {N : Matrix I I ℂ} (hN : N.IsHermitian) {u : ℝ} (hu : 0 ≤ u) :
    geoRoot (u • N) = Real.sqrt u • geoRoot N := by
  unfold geoRoot
  rw [← cfc_comp_const_mul u Real.sqrt N Real.continuous_sqrt.continuousOn hN.isSelfAdjoint,
    ← cfc_const_mul (Real.sqrt u) _ N (geo_cfc_cont hN _)]
  exact cfc_congr fun x _ => Real.sqrt_mul hu x

/-- Kernel overlap forces the half-power moment to diverge. -/
private lemma geo_missing_support [Nonempty I] {ρ σ : Matrix I I ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : σ.PosSemidef) (hmiss : ¬ SupportIncluded ρ σ) :
    geometricD (3/2) ρ σ = ⊤ := by
  let R := geoRoot ρ
  let K := geoKerProj σ
  let N := R*K*R
  have hR : Rᴴ = R := (geo_root_psd hρ.1).isHermitian.eq
  have hK : K.PosSemidef := geo_ker_psd hσ.isHermitian
  have hN : N.PosSemidef := by simpa only [N, hR] using hK.conjTranspose_mul_mul_same R
  have hNK : K * K = K := geo_ker_sq hσ.isHermitian
  have hNne : N ≠ 0 := by
    have hNR : (K*R)ᴴ*(K*R) = N := by
      rw [conjTranspose_mul, hR, hK.isHermitian.eq]
      change (R*K)*(K*R) = R*K*R
      rw [← mul_assoc (R*K), mul_assoc R K K, hNK]
    intro hzero
    apply (geo_support_iff hρ.1 hσ.isHermitian).not.mp hmiss
    exact Matrix.conjTranspose_mul_self_eq_zero.mp (hNR.trans hzero)
  have hNle : N ≤ ρ := by
    apply Matrix.le_iff.mpr
    have hP := Matrix.le_iff.mp (geo_ker_le_one hσ.isHermitian)
    have hps := hP.conjTranspose_mul_mul_same R
    rw [hR, mul_sub, sub_mul, mul_one, geo_root_sq hρ.1] at hps
    exact hps
  let c := (ρ * geoRoot N).trace.re
  have hc : 0 < c := by
    have hnon := geo_trace_prod_nonneg (Matrix.le_iff.mp hNle) (geo_root_psd hN)
    simp only [sub_mul, trace_sub, Complex.sub_re, sub_nonneg] at hnon
    exact (geo_trace_root_self_pos hN hNne).trans_le hnon
  have hLower {e : ℝ} (he : 0 < e) : Real.sqrt e⁻¹ * c ≤ geoMoment ρ (geoAug ρ (geoInvShift σ e)) (1/2) := by
    have hi : e⁻¹ • K ≤ geoInvShift σ e := by
      unfold K geoKerProj geoInvShift
      rw [← cfc_const_mul _ _ σ (geo_cfc_cont hσ.isHermitian _)]
      apply (cfc_le_iff _ _ σ (geo_cfc_cont hσ.isHermitian _) (geo_cfc_cont hσ.isHermitian _)
        hσ.isHermitian.isSelfAdjoint).mpr
      rw [hσ.isHermitian.spectrum_real_eq_range_eigenvalues]
      rintro _ ⟨i, rfl⟩
      split_ifs with hi
      · simp [hi]
      · simpa using (inv_nonneg.mpr (add_nonneg (hσ.eigenvalues_nonneg i) he.le))
    let B := geoAug ρ (geoInvShift σ e)
    have hB : B.PosDef := geo_aug_pd hρ.1 (geo_invShift_pd hσ he)
    have hL : e⁻¹ • N ≤ B := by
      apply Matrix.le_iff.mpr
      have h := (Matrix.le_iff.mp hi).conjTranspose_mul_mul_same R
      rw [hR, mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h
      unfold B geoAug
      rw [add_sub_right_comm]
      exact h.add (geo_ker_psd hρ.1.isHermitian)
    have hu : (e⁻¹ • N).PosSemidef := hN.smul (inv_nonneg.mpr he.le)
    have hS : geoRoot (e⁻¹ • N) ≤ geoRoot B := by
      rw [geo_root_eq_sqrt hu, geo_root_eq_sqrt hB.posSemidef]
      exact CFC.sqrt_le_sqrt _ _ hL
    have hn := geo_trace_prod_nonneg hρ.1 (Matrix.le_iff.mp hS)
    rw [mul_sub, trace_sub, Complex.sub_re, sub_nonneg, geo_root_scale hN.isHermitian (inv_nonneg.mpr he.le),
      Algebra.mul_smul_comm, Matrix.trace_smul] at hn
    have hsmul (r : ℝ) (z : ℂ) : (r • z).re = r*z.re := Complex.smul_re r z
    rw [hsmul] at hn
    exact hn.trans_eq (by
      unfold geoMoment geoRoot
      have h' : cfc Real.sqrt B = cfc (fun x : ℝ => x^(1/2 : ℝ)) B :=
        cfc_congr fun x _ => Real.sqrt_eq_rpow x
      change (ρ * cfc Real.sqrt B).trace.re = (ρ * cfc (fun x : ℝ => x^(1/2 : ℝ)) B).trace.re
      rw [h'])
  have hev : (fun e : ℝ => Real.sqrt e⁻¹ * c) ≤ᶠ[𝓝[>] (0 : ℝ)]
      (fun e => geoMoment ρ (geoAug ρ (geoInvShift σ e)) (1/2)) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with e he using hLower he
  have htInv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  have htSqrt : Tendsto Real.sqrt atTop atTop := by
    rw [show Real.sqrt = (fun x : ℝ => x^(1/2 : ℝ)) from funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  have ht := tendsto_atTop_mono' _ hev ((htSqrt.comp htInv).atTop_mul_const hc)
  have htLog := (Real.tendsto_logb_atTop (by norm_num : 1 < (2 : ℝ))).comp ht
  have htDiv : Tendsto (fun e => Real.logb 2 (geoMoment ρ (geoAug ρ (geoInvShift σ e)) (1/2)) / (1/2))
      (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [Function.comp_apply, div_eq_mul_inv] using (htLog.atTop_mul_const (show 0 < (1/2 : ℝ)⁻¹ by norm_num))
  rw [show (3/2 : ℝ) = 1+1/2 by norm_num]
  exact geoD_of_limit hρ hσ (1/2) (EReal.tendsto_coe_atTop.comp htDiv)

end MatrixLemmas

private lemma geo_exp_coe (r : ℝ) : exp2Ext (r : EReal) = ((2 : ℝ)^r : ℝ) := by
  simp [exp2Ext]

private lemma geo_exp_ne_bot (a : EReal) : exp2Ext a ≠ ⊥ := by
  induction a with
  | bot => simp [exp2Ext]
  | coe r => simp [exp2Ext]
  | top => simp [exp2Ext]

attribute [local instance] Classical.decEq

theorem solution {I : Type} [Fintype I] [Nonempty I]
    (rho sigma : QAlgorithms.Papers.Independent.Information100.P21.Op I)
    (hrho : IsDensityMatrix rho) (hsigma : sigma.PosSemidef) :
    3 ≤ geometricNu rho sigma ∧
      ∀ delta : ℝ, GeometricDelta rho sigma delta →
        geometricD (1+delta) rho sigma ≤ bsD rho sigma +
          ((4*delta*(Real.logb 2 (geometricNu rho sigma).toReal)^2 : ℝ) : EReal) := by
  by_cases h : SupportIncluded rho sigma
  · let B := geoAug rho (geoInvSupported sigma 0)
    have hB : B.PosDef := geo_aug_pd hrho.1 (geo_invSupported_pd hsigma le_rfl)
    let w := geoWeight hB.isHermitian rho
    let x := hB.isHermitian.eigenvalues
    let m := fun r : ℝ => ∑ i, w i * (x i)^r
    let ν := m (1/2) + m (-1/2) + 1
    have hM (r : ℝ) : geoMoment rho B r = m r := geo_trace_cfc hB.isHermitian rho _
    have hPos (r : ℝ) : 0 < m r := hM r ▸ geo_moment_pos hB hrho r
    have hD (r : ℝ) : geometricD (1+r) rho sigma = ((Real.logb 2 (m r) / r : ℝ) : EReal) := by
      rw [← hM r]
      exact geoD_support hrho hsigma h r
    have hbs : bsD rho sigma = ((∑ i, w i * Real.logb 2 (x i) : ℝ) : EReal) := by
      rw [geo_bs_support hrho.1 hsigma h]
      change ((rho * cfc (Real.logb 2) B).trace.re : EReal) = _
      rw [geo_trace_cfc hB.isHermitian]
    have hν : geometricNu rho sigma = (ν : EReal) := by
      have ha : geometricD (3/2) rho sigma = ((Real.logb 2 (m (1/2)) / (1/2) : ℝ) : EReal) := by
        rw [show (3/2 : ℝ) = 1+(1/2) by norm_num, hD]
      have hb : geometricD (1/2) rho sigma = ((Real.logb 2 (m (-1/2)) / (-1/2) : ℝ) : EReal) := by
        conv_lhs => rw [show (1/2 : ℝ) = 1+(-1/2) by norm_num]
        exact hD _
      rw [geometricNu, ha, hb, ← EReal.coe_mul, ← EReal.coe_mul, geo_exp_coe, geo_exp_coe,
        show (1/2 : ℝ)*(Real.logb 2 (m (1/2))/(1/2)) = Real.logb 2 (m (1/2)) by ring,
        show (-1/2 : ℝ)*(Real.logb 2 (m (-1/2))/(-1/2)) = Real.logb 2 (m (-1/2)) by ring,
        Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num) (hPos _),
        Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num) (hPos _)]
      simp only [← EReal.coe_one, ← EReal.coe_add, ν]
    have hscalar := geo_scalar w x (geo_weight_nonneg hB.isHermitian hrho.1)
      (geo_weights_sum hB.isHermitian hrho) hB.eigenvalues_pos
    refine ⟨?_, ?_⟩
    · rw [hν]
      change ((3 : ℝ) : EReal) ≤ (ν : EReal)
      exact EReal.coe_le_coe hscalar.1
    · intro δ hδ
      have hdom := hδ.2.2.2
      rw [hν, EReal.toReal_coe] at hdom
      rw [hD, hbs, hν, EReal.toReal_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hscalar.2 δ hδ.2.2.1 hdom
  · have htop : geometricNu rho sigma = ⊤ := by
      unfold geometricNu
      rw [geo_missing_support hrho hsigma h, EReal.coe_mul_top_of_pos (by norm_num),
        show exp2Ext ⊤ = ⊤ by simp [exp2Ext], EReal.top_add_of_ne_bot (geo_exp_ne_bot _)]
      exact EReal.top_add_coe 1
    refine ⟨htop ▸ le_top, ?_⟩
    intro δ hδ
    exact False.elim (hδ.1 htop)
