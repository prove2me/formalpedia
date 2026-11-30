-- Prove2me | solution 1 for FourierNeuralOperator.fno_approximates_fourier_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:02:43.395178+00:00
-- url     : https://prove2.me/submissions/16aefe2f-1d86-4478-8de0-4be8d041c936

import Mathlib
import Definitions.hex_21.hex_3a.Def_FourierNeuralOperator_Basic

open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem _root_.solution {d : ℕ} (σ : ℝ → ℝ) (hσ : IsActivation σ)
    (B : ℝ) (hB : 0 < B) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ Nn : FNO d (Fin 1) (Fin 2 × freqBox d N),
      (∀ v : TorusFun d (Fin 1), MemL2 v → ∀ x y, Nn.eval σ v x = Nn.eval σ v y) ∧
      ∀ v : TorusFun d (Fin 1), MemL2 v → l2Norm v ≤ ENNReal.ofReal B →
        ∀ (k : freqBox d N) (x : Fin d → ℝ),
          |(fourierCoeff v k.1 0).re - Nn.eval σ v x (0, k)| ≤ ε ∧
          |(fourierCoeff v k.1 0).im - Nn.eval σ v x (1, k)| ≤ ε := by
  classical
  have hd : ∃ x, deriv σ x ≠ 0 := by
    by_contra! hz
    have hdiff : Differentiable ℝ σ := hσ.2.2.differentiable (by norm_num)
    exact hσ.1 ⟨Polynomial.C (σ 0), fun x => by
      simpa only [Polynomial.eval_C] using is_const_of_deriv_eq_zero hdiff hz x 0⟩
  have hdd : ∃ x, deriv (deriv σ) x ≠ 0 := by
    by_contra! hz
    have hC : ContDiff ℝ 2 (deriv σ) := hσ.2.2.deriv' 
    have hc := is_const_of_deriv_eq_zero (hC.differentiable (by norm_num)) hz
    let g := fun x => σ x - deriv σ 0 * x
    have hf := hσ.2.2.differentiable (by norm_num)
    have hg (x : ℝ) : HasDerivAt g 0 x := by
      simpa [g, Pi.sub_def, hc x 0] using ((hf x).hasDerivAt.sub ((hasDerivAt_id x).const_mul (deriv σ 0)))
    have hconst := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt) (fun x => (hg x).deriv)
    refine hσ.1 ⟨Polynomial.C (σ 0) + Polynomial.C (deriv σ 0) * Polynomial.X, fun x => ?_⟩
    have hh := hconst x 0
    simp [g] at hh
    simp
    linarith
  have meanLayer {n : ℕ} (v : TorusFun d (Fin n)) (x : Fin d → ℝ) (i : Fin n) :
      fourierMultiplier 0 (fun _ => 1) v x i = (fourierCoeff v 0 i).re := by
    have hbox : freqBox d 0 = {0} := by
      ext k
      simp [freqBox, funext_iff]
    simp [fourierMultiplier, hbox, Matrix.one_apply, ite_mul, fourierChar, pairing]
  have segment (f g : ℝ → ℝ) (hg : ∀ s, HasDerivAt f (g s) s) :
      ∃ s ∈ Set.Ioo (0:ℝ) 1, f 1 - f 0 = g s := by
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope (f := f) (f' := g)
      (show (0:ℝ) < 1 by norm_num) (fun s _ => (hg s).continuousAt.continuousWithinAt)
      (fun s _ => hg s)
    exact ⟨s, hs, by simpa using he.symm⟩
  have mixed (a u v : ℝ) : ∃ s ∈ Set.Ioo (0:ℝ) 1, ∃ t ∈ Set.Ioo (0:ℝ) 1,
      σ (a+u+v) - σ (a+u) - (σ (a+v) - σ a) =
        deriv (deriv σ) (a+s*u+t*v) * v * u := by
    have lin (b w s : ℝ) : HasDerivAt (fun t : ℝ => b+t*w) w s := by
      simpa using ((hasDerivAt_id s).mul_const w).const_add b
    have D := hσ.2.2.differentiable (by norm_num)
    have D' : Differentiable ℝ (deriv σ) := (hσ.2.2.deriv' : ContDiff ℝ 2 _).differentiable (by norm_num)
    obtain ⟨s,hs,he⟩ := segment (fun z => σ (a+z*u+v) - σ (a+z*u)) _ (fun z =>
      (((D _).hasDerivAt.comp z ((lin a u z).add_const v)).sub
        ((D _).hasDerivAt.comp z (lin a u z))))
    obtain ⟨t,ht,he'⟩ := segment (fun z => deriv σ (a+s*u+z*v)) _
      (fun z => (D' _).hasDerivAt.comp z (lin (a+s*u) v z))
    refine ⟨s,hs,t,ht,?_⟩
    simp only [one_mul, zero_mul, add_zero, Function.comp_apply, Pi.sub_apply] at he he'
    rw [← he']
    linarith only [he]
  obtain ⟨a, ha⟩ := hdd
  have productApprox (M η : ℝ) (hM : 0 < M) (hη : 0 < η) :
      ∃ h : ℝ, 0 < h ∧ ∀ u v : ℝ, |u| ≤ M → |v| ≤ 1 →
        |(σ (a+h*u+h*v) - σ (a+h*u) - (σ (a+h*v) - σ a)) /
          (deriv (deriv σ) a * h^2) - u*v| ≤ η := by
    let C := deriv (deriv σ)
    have hC : Continuous C := ((hσ.2.2.deriv' : ContDiff ℝ 2 _).deriv' (n := 1)).continuous
    have hCa : 0 < |C a| := abs_pos.mpr ha
    obtain ⟨r,hr,H⟩ := (Metric.continuousAt_iff.mp (hC.continuousAt (x := a)))
      (η * |C a| / M) (by positivity)
    let h := r / (2*(M+1))
    have hh : 0 < h := by dsimp [h]; positivity
    refine ⟨h,hh,fun u v hu hv => ?_⟩
    obtain ⟨s,hs,t,ht,E⟩ := mixed a (h*u) (h*v)
    let p := a+s*(h*u)+t*(h*v)
    have rad : dist p a < r := by
      rw [Real.dist_eq]
      change |a+s*(h*u)+t*(h*v)-a| < r
      rw [show a+s*(h*u)+t*(h*v)-a = s*(h*u)+t*(h*v) by ring]
      apply lt_of_le_of_lt (abs_add_le ..)
      simp only [abs_mul, abs_of_pos hh, abs_of_pos hs.1, abs_of_pos ht.1]
      calc
        _ ≤ 1*(h*M)+1*(h*1) := by gcongr <;> first | exact hs.2.le | exact ht.2.le
        _ < r := by dsimp [h]; field_simp; nlinarith
    have err := H rad
    rw [Real.dist_eq] at err
    rw [E]
    change |C p * (h*v) * (h*u) / (C a*h^2) - u*v| ≤ η
    rw [show C p * (h*v) * (h*u) / (C a*h^2) - u*v =
      (C p-C a)*u*v/(C a) by field_simp [show C a ≠ 0 from ha, hh.ne'] <;> ring]
    rw [abs_div, abs_mul, abs_mul, div_le_iff₀ hCa]
    calc
      _ ≤ (η*|C a|/M)*M*1 := by gcongr <;> exact err.le
      _ = _ := by field_simp
  have isolateMode {n : ℕ} (w : TorusFun d (Fin n)) (k : freqBox d N) (j i : Fin n)
      (c : ℂ) (x : Fin d → ℝ) :
      fourierMultiplier N (fun l _ m => if l = k.val ∧ m = j then c else 0) w x i =
        (c * fourierCoeff w k.val j * fourierChar k.val x).re := by
    unfold fourierMultiplier
    congr 1
    rw [Finset.sum_eq_single_of_mem k.val k.property]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro m _ hm
        simp [hm]
    · intro l _ hl
      simp [hl]
  have recover (z : ℂ) (k : Fin d → ℤ) (x : Fin d → ℝ) :
      let e := fourierChar k x
      (z*e).re*e.re + (z*e).im*e.im = z.re ∧
      (z*e).im*e.re - (z*e).re*e.im = z.im := by
    let e := fourierChar k x
    have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hu := Complex.sq_norm e
    rw [he, one_pow, Complex.normSq_apply] at hu
    change (z*e).re*e.re + (z*e).im*e.im = z.re ∧
      (z*e).im*e.re - (z*e).re*e.im = z.im
    simp only [Complex.mul_re, Complex.mul_im]
    constructor
    · linear_combination -z.re * hu
    · linear_combination -z.im * hu
  let μ := torusMeasure d
  letI : IsFiniteMeasure μ :=
    ⟨by change torusMeasure d Set.univ < ⊤
        rw [Measure.restrict_apply_univ]
        exact isCompact_Icc.measure_lt_top⟩
  have coefficientBound (v : TorusFun d (Fin 1)) (hv : MemL2 v)
      (hb : l2Norm v ≤ ENNReal.ofReal B) (k : Fin d → ℤ) :
      ‖fourierCoeff v k 0‖ ≤ ((2*Real.pi)^d)⁻¹ * (μ.real Set.univ + B^2) := by
    have hi : Integrable (fun x => v x 0 ^ 2) μ := (hv 0).integrable_sq
    have hs : ∫ x, v x 0 ^ 2 ∂μ ≤ B^2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp
      rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
        ENNReal.ofReal_pow hB.le]
      have hsq := pow_le_pow_left' hb 2
      unfold l2Norm at hsq
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hsq
      simpa [μ, Fin.sum_univ_one] using hsq
    have hmaj := MeasureTheory.norm_integral_le_of_norm_le
      ((integrable_const (1:ℝ) : Integrable (fun _ => (1:ℝ)) μ).add hi)
      (f := fun x => (v x 0 : ℂ) * fourierChar (-k) x)
      (ae_of_all μ fun x => by
        simp only [norm_mul, fourierChar, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_nonneg (|v x 0| - 1), sq_abs (v x 0)])
    simp only [Pi.add_apply] at hmaj
    rw [integral_add (integrable_const _) hi, integral_const] at hmaj
    unfold fourierCoeff
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change ‖∫ x, (v x 0 : ℂ) * fourierChar (-k) x ∂μ‖ ≤ _
    exact (by simpa using hmaj : _ ≤ μ.real Set.univ + ∫ x, v x 0 ^ 2 ∂μ).trans
      (add_le_add_right hs _)
  let V := (2 * Real.pi)^d
  have hV : 0 < V := by dsimp [V]; positivity
  have volumeBox : μ.real Set.univ = V := by
    simp [μ, Measure.real, torusBox, V, Real.volume_Icc_pi_toReal
      (show (0 : Fin d → ℝ) ≤ (fun _ => 2 * Real.pi) from fun _ => Real.two_pi_pos.le)]
  let avg (f : (Fin d → ℝ) → ℝ) := V⁻¹ * ∫ x, f x ∂μ
  have zeroCoeff {ι : Type} (w : TorusFun d ι) (i : ι) :
      fourierCoeff w 0 i = (avg (fun x => w x i) : ℂ) := by
    simp [fourierCoeff, fourierChar, pairing, avg, V, μ, integral_complex_ofReal]
  have avgBound (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) (b η : ℝ)
      (he : ∀ x, |f x - b| ≤ η) : |avg f - b| ≤ η := by
    have hi : Integrable f μ := ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn
    have h := norm_integral_le_of_norm_le (integrable_const (μ := μ) η)
      (f := fun x => f x - b) (ae_of_all μ he)
    rw [integral_sub hi (integrable_const b), integral_const, integral_const,
      volumeBox, Real.norm_eq_abs, smul_eq_mul, smul_eq_mul] at h
    change |V⁻¹ * _ - b| ≤ η
    rw [show V⁻¹ * (∫ x, f x ∂μ) - b = V⁻¹ * ((∫ x, f x ∂μ) - V*b) by
      field_simp <;> ring, abs_mul, abs_of_pos (inv_pos.mpr hV)]
    calc
      _ ≤ V⁻¹ * (V * η) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hV.le)
      _ = η := by field_simp
  let M := V⁻¹ * (μ.real Set.univ + B^2) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨h,hh,hprod⟩ := productApprox M (ε/4) hM (by positivity)
  let prodApp (u t : ℝ) := (σ (a+h*u+h*t) - σ (a+h*u) - (σ (a+h*t) - σ a)) /
    (deriv (deriv σ) a * h^2)
  let component (z : ℂ) (k : Fin d → ℤ) (x : Fin d → ℝ) :=
    let e := fourierChar k x
    prodApp (z*e).re e.re + prodApp (z*e).im e.im
  have demod (z : ℂ) (hz : ‖z‖ ≤ M) (k : Fin d → ℤ) :
      |avg (component z k) - z.re| ≤ ε/2 := by
    have cont : Continuous (fourierChar k) := by unfold fourierChar pairing; fun_prop
    apply avgBound
    · have hσc := hσ.2.2.continuous
      dsimp only [component, prodApp]
      fun_prop
    intro x
    let e := fourierChar k x
    have hn : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hze : ‖z * e‖ ≤ M := by rwa [norm_mul, hn, mul_one]
    have A := hprod (z*e).re e.re ((Complex.abs_re_le_norm _).trans hze)
      ((Complex.abs_re_le_norm _).trans hn.le)
    have C := hprod (z*e).im e.im ((Complex.abs_im_le_norm _).trans hze)
      ((Complex.abs_im_le_norm _).trans hn.le)
    have reconstruction := (recover z k x).1
    change |prodApp (z*e).re e.re + prodApp (z*e).im e.im - z.re| ≤ _
    rw [← reconstruction]
    change |prodApp (z*e).re e.re + prodApp (z*e).im e.im -
      ((z*e).re*e.re + (z*e).im*e.im)| ≤ _
    rw [show ∀ A B C D : ℝ, A+B-(C+D) = (A-C)+(B-D) by intros <;> ring]
    exact (abs_add_le ..).trans ((add_le_add A C).trans (by linarith))
  have twoLayers {n : ℕ} (j₀ : Fin n) (k : Fin n → freqBox d N)
      (c : Fin n → ℂ) (b₁ : TorusFun d (Fin n)) (hc : ∀ i, Continuous (fun x => b₁ x i))
      (b₂ : Fin n → ℝ) (mix : Matrix (Fin n) (Fin n) ℝ)
      (Q : Matrix (Fin 2 × freqBox d N) (Fin n) ℝ) :
      ∃ A : FNO d (Fin 1) (Fin 2 × freqBox d N),
        ∀ v x, A.eval σ v x = Q.mulVec (fun i => σ (b₂ i +
          ∑ j, mix i j * avg (fun y => σ (b₁ y j +
            (c j * fourierCoeff v (k j).val 0 * fourierChar (k j).val y).re)))) := by
    let P₁ (l : Fin d → ℤ) (i j : Fin n) : ℂ :=
      if l = (k i).val ∧ j = j₀ then c i else 0
    let P₂ (l : Fin d → ℤ) (i j : Fin n) : ℂ := if l = 0 then mix i j else 0
    let A : FNO d (Fin 1) (Fin 2 × freqBox d N) := {
      lift := n, depth := 2, modes := N, R := fun _ _ => 1, Q := Q, W := 0,
      b := fun l => if l = 0 then b₁ else fun _ => b₂,
      P := fun l => if l = 0 then P₁ else P₂
      b_memL2 := by
        intro l
        split_ifs
        · intro i
          exact (memLp_two_iff_integrable_sq (hc i).aestronglyMeasurable).2
            (((hc i).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
        · exact fun i => (memLp_const (μ := μ) (b₂ i)) }
    refine ⟨A, fun v x => ?_⟩
    let w : TorusFun d (Fin n) := fun y => A.R.mulVec (v y)
    have liftEq (y) (j : Fin n) : w y j = v y 0 := by
      simp [w, A, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    let u := A.layer σ 0 w
    have hu (y) (i : Fin n) : u y i = σ (b₁ y i +
        (c i * fourierCoeff v (k i).val 0 * fourierChar (k i).val y).re) := by
      have hrow : fourierMultiplier N P₁ w y i =
          fourierMultiplier N (fun l _ j => if l = (k i).val ∧ j = j₀ then c i else 0) w y i := rfl
      have hcoef : fourierCoeff w (k i).val j₀ = fourierCoeff v (k i).val 0 := by
        simp only [fourierCoeff, liftEq]
      change σ ((0 : Matrix (Fin n) (Fin n) ℝ).mulVec (w y) i + b₁ y i +
        fourierMultiplier N P₁ w y i) = _
      rw [hrow, isolateMode, hcoef]
      simp
    have hk₀ : (0 : Fin d → ℤ) ∈ freqBox d N := by simp [freqBox]
    have hav (i : Fin n) : fourierMultiplier N P₂ u x i =
        ∑ j, mix i j * avg (fun y => u y j) := by
      unfold fourierMultiplier
      rw [Finset.sum_eq_single_of_mem 0 hk₀]
      · simp [P₂, zeroCoeff, fourierChar, pairing, Complex.re_sum]
      · intro l _ hl
        simp [P₂, hl]
    change Q.mulVec (A.layer σ 1 u x) = _
    congr 1
    funext i
    simp [FNO.layer, A, hav, hu]
  obtain ⟨a₁, ha₁⟩ := hd
  have scalarApprox (B η : ℝ) (hB : 0 < B) (hη : 0 < η) :
      ∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, |t| ≤ B →
        |(σ (a₁ + h*t) - σ a₁) / (h * deriv σ a₁) - t| ≤ η := by
    let D := deriv σ a₁
    have hD : 0 < |D| := abs_pos.mpr ha₁
    have hdif := ((hσ.2.2.differentiable (by norm_num)) a₁).hasDerivAt
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (hdif.isLittleO.bound (show 0 < η * |D| / B by positivity))
    let h := r / (2 * B)
    have hh : 0 < h := by dsimp [h]; positivity
    refine ⟨h, hh, fun t ht => ?_⟩
    have hrad : h * B < r := by dsimp [h]; field_simp; nlinarith
    have hdist : dist (a₁ + h*t) a₁ < r := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hh.le) hrad
    have hb := hball hdist
    simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul] at hb
    change |(σ (a₁ + h*t) - σ a₁) / (h * D) - t| ≤ η
    rw [div_sub' (mul_ne_zero hh.ne' ha₁), abs_div, abs_mul, abs_of_pos hh,
      div_le_iff₀ (mul_pos hh hD)]
    calc
      _ = |σ (a₁ + h*t) - σ a₁ - h*t*D| := by dsimp [D]; ring_nf
      _ ≤ η * |D| / B * |h*t| := hb
      _ ≤ η * |D| / B * (h*B) := by
        rw [abs_mul, abs_of_pos hh]; gcongr
      _ = _ := by field_simp <;> ring
  let Out := Fin 2 × freqBox d N
  let phase (p : Out) : ℂ := if p.1 = 0 then 1 else -Complex.I
  let rot (s : Fin 2) : ℂ := if s = 0 then 1 else -Complex.I
  let Idx := Out × Fin 2 × Fin 4
  let idx := Fintype.equivFin Idx
  let freq (j : Idx) := j.1.2
  let bias (j : Idx) (x : Fin d → ℝ) : ℝ :=
    if j.2.2 = 0 ∨ j.2.2 = 2 then
      a + h * (rot j.2.1 * fourierChar (freq j).val x).re else a
  let coeff (j : Idx) : ℂ := if j.2.2 = 0 ∨ j.2.2 = 1 then
    (h : ℂ) * rot j.2.1 * phase j.1 else 0
  let channel (v : TorusFun d (Fin 1)) (j : Idx) (x : Fin d → ℝ) :=
    σ (bias j x + (coeff j * fourierCoeff v (freq j).val 0 * fourierChar (freq j).val x).re)
  have hbias (j : Idx) : Continuous (bias j) := by
    unfold bias
    split_ifs
    · unfold fourierChar pairing
      fun_prop
    · exact continuous_const
  have hch (v : TorusFun d (Fin 1)) (j : Idx) : Continuous (channel v j) := by
    apply hσ.2.2.continuous.comp
    change Continuous (fun x => bias j x + _)
    have hb := hbias j
    have hc : Continuous (fourierChar (freq j).val) := by unfold fourierChar pairing; fun_prop
    fun_prop
  let den := deriv (deriv σ) a * h^2
  let diff (f : Fin 4 → ℝ) := (f 0 - f 1 - (f 2 - f 3)) / den
  have prodChannels (v : TorusFun d (Fin 1)) (p : Out) (s : Fin 2) (x : Fin d → ℝ) :
      diff (fun t => channel v (p,s,t) x) =
        prodApp (rot s * (phase p * fourierCoeff v p.2.val 0 * fourierChar p.2.val x)).re
          (rot s * fourierChar p.2.val x).re := by
    let r := rot s
    let q := phase p
    let z := fourierCoeff v p.2.val 0
    let e := fourierChar p.2.val x
    let t := h * (r * e).re
    let u := h * (r * (q * z * e)).re
    have scale : (((h : ℂ) * r * q) * z * e).re = u := by
      simp only [u, mul_assoc, Complex.re_ofReal_mul]
    have az : ((0 : ℂ) * z * e).re = 0 := by simp
    let m := (((h : ℂ) * r * q) * z * e).re
    let b := ((0 : ℂ) * z * e).re
    change (σ (a+t+m) - σ (a+m) - (σ (a+t+b) - σ (a+b))) / den =
      (σ (a+u+t) - σ (a+u) - (σ (a+t) - σ a)) / den
    dsimp only [m, b]
    rw [scale, az, add_zero, add_zero, add_right_comm a t u]
  have both (v : TorusFun d (Fin 1)) (p : Out) (x : Fin d → ℝ) :
      diff (fun t => channel v (p,0,t) x) + diff (fun t => channel v (p,1,t) x) =
        component (phase p * fourierCoeff v p.2.val 0) p.2.val x := by
    simp [prodChannels, rot, component, Complex.mul_re]
  have avgDiff (f : Fin 4 → (Fin d → ℝ) → ℝ) (hf : ∀ t, Continuous (f t)) :
      avg (fun x => diff (fun t => f t x)) = diff (fun t => avg (f t)) := by
    have hi (t) : Integrable (f t) μ := (hf t).continuousOn.integrableOn_compact isCompact_Icc
    have h01 : Integrable (fun x => f 0 x - f 1 x) μ := (hi 0).sub (hi 1)
    have h23 : Integrable (fun x => f 2 x - f 3 x) μ := (hi 2).sub (hi 3)
    simp only [diff, avg, div_eq_mul_inv, integral_mul_const,
      integral_sub h01 h23,
      integral_sub (hi 0) (hi 1), integral_sub (hi 2) (hi 3)]
    ring
  let value (v : TorusFun d (Fin 1)) (p : Out) :=
    diff (fun t => avg (channel v (p,0,t))) + diff (fun t => avg (channel v (p,1,t)))
  have valueEq (v : TorusFun d (Fin 1)) (p : Out) :
      value v p = avg (component (phase p * fourierCoeff v p.2.val 0) p.2.val) := by
    have hi (s : Fin 2) : Integrable (fun x => diff (fun t => channel v (p,s,t) x)) μ := by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply Continuous.continuousOn
      unfold diff
      fun_prop (disch := apply hch)
    unfold value
    rw [← avgDiff (fun t => channel v (p,0,t)) (fun _ => hch _ _),
      ← avgDiff (fun t => channel v (p,1,t)) (fun _ => hch _ _)]
    simp only [avg, ← mul_add, ← integral_add (hi 0) (hi 1), both]
  obtain ⟨δ,hδ,hid⟩ := scalarApprox (M + ε) (ε/2) (by positivity) (by positivity)
  let n := Fintype.card Idx
  have hz : (0 : Fin d → ℤ) ∈ freqBox d N := by simp [freqBox]
  let start : Idx := ((0,⟨0,hz⟩),0,0)
  letI : Nonempty (Fin n) := ⟨idx start⟩
  let pick (j : Idx) (l : Fin n) : ℝ := if l = idx j then 1 else 0
  have select (j : Idx) (f : Fin n → ℝ) :
      ∑ l, pick j l * f l = f (idx j) := by simp [pick, ite_mul]
  let row (p : Out) (l : Fin n) :=
    diff (fun t => pick (p,0,t) l) + diff (fun t => pick (p,1,t) l)
  have rowEval (p : Out) (f : Fin n → ℝ) : ∑ l, row p l * f l =
      diff (fun t => f (idx (p,0,t))) + diff (fun t => f (idx (p,1,t))) := by
    simp only [row, diff, div_eq_inv_mul, add_mul, sub_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, select]
  let mix (i l : Fin n) := if (idx.symm i).2.2 = 0 then δ * row (idx.symm i).1 l else 0
  let gain := (δ * deriv σ a₁)⁻¹
  let Q (p : Out) (l : Fin n) := gain * (pick (p,0,0) l - pick (p,0,1) l)
  obtain ⟨A, hA⟩ := twoLayers (idx start) (fun i => freq (idx.symm i))
    (fun i => coeff (idx.symm i)) (fun x i => bias (idx.symm i) x)
    (fun i => hbias _) (fun _ => a₁) mix Q
  have output (v : TorusFun d (Fin 1)) (x : Fin d → ℝ) (p : Out) :
      A.eval σ v x p = (σ (a₁ + δ * value v p) - σ a₁) / (δ * deriv σ a₁) := by
    rw [hA]
    change (∑ i, Q p i * σ (a₁ + ∑ l, mix i l * avg (channel v (idx.symm l)))) = _
    simp only [Q, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, select]
    simp [mix, rowEval, ← Finset.mul_sum, mul_assoc, gain, value, div_eq_inv_mul]
  refine ⟨A, fun v _ x y => funext (fun p => (output v x p).trans (output v y p).symm), ?_⟩
  intro v hv hb k x
  have estimate (p : Out) :
      |(phase p * fourierCoeff v p.2.val 0).re - A.eval σ v x p| ≤ ε := by
    let z := phase p * fourierCoeff v p.2.val 0
    have hp : ‖phase p‖ = 1 := by unfold phase; split_ifs <;> simp
    have hzM : ‖z‖ ≤ M := by
      dsimp [z]
      rw [norm_mul, hp, one_mul]
      exact (coefficientBound v hv hb _).trans (by dsimp [M,V]; linarith)
    have he : |value v p - z.re| ≤ ε/2 := by rw [valueEq]; exact demod z hzM _
    have hvM : |value v p| ≤ M + ε := by
      have htri := abs_add_le (value v p - z.re) z.re
      rw [sub_add_cancel] at htri
      linarith [(Complex.abs_re_le_norm z).trans hzM]
    have he' := hid _ hvM
    rw [output, abs_sub_comm]
    change |(σ (a₁ + δ * value v p) - σ a₁) / (δ * deriv σ a₁) - z.re| ≤ ε
    exact (abs_sub_le _ (value v p) _).trans ((add_le_add he' he).trans (by linarith))
  constructor
  · simpa [phase] using estimate (0,k)
  · simpa [phase, Complex.mul_re] using estimate (1,k)

end FourierNeuralOperator
