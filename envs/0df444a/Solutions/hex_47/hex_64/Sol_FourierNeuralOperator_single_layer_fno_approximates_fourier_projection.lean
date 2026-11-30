-- Prove2me | solution 1 for FourierNeuralOperator.single_layer_fno_approximates_fourier_projection
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-29T00:58:01.252935+00:00
-- url     : https://prove2.me/submissions/eb901513-d4c6-4dde-879b-d85ff0ad8863

import Mathlib
import Definitions.hex_21.hex_3a.Def_FourierNeuralOperator_Basic

section
open MeasureTheory Set FourierNeuralOperator
open scoped Pointwise

namespace AetherFourier
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
noncomputable def representative {d : ℕ} (t : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  (2*Real.pi) • ((UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val)

theorem representative_coe {d : ℕ} (x : Fin d → ℝ) (hx : ∀ i, x i ∈ Ioc (0:ℝ) 1) :
    representative (fun i => (x i : UnitAddCircle)) = (2*Real.pi) • x := by
  unfold representative
  congr 1
  funext i
  change ((AddCircle.equivIoc 1 0 (x i : UnitAddCircle)).val) = x i
  apply AddCircle.equivIoc_coe_of_mem
  simpa using hx i

theorem char_scale {d : ℕ} (k : Fin d → ℤ) (x : Fin d → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : UnitAddCircle)) = fourierChar k ((2*Real.pi) • x) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, div_one,
    fourierChar,pairing,Complex.ofReal_sum,Finset.sum_mul,← Complex.exp_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,Complex.ofReal_one,div_one]
  ring

theorem integral_transport {d : ℕ} (F : (Fin d → ℝ) → ℂ) :
    ∫ t : UnitAddTorus (Fin d), F (representative t) =
      ((((2*Real.pi)^d)⁻¹:ℝ):ℂ) * ∫ x in torusBox d, F x := by
  let U : Set (Fin d → ℝ) := Icc 0 1
  let V : Set (Fin d → ℝ) := {x | ∀ i, x i ∈ Ioc (0:ℝ) 1}
  have P : 0 < 2*Real.pi := by positivity
  have ea : V =ᵐ[volume] U := by
    have ev : V = Set.univ.pi (fun _ : Fin d => Ioc (0:ℝ) 1) := by ext y; simp [V]
    rw [ev, volume_pi]
    simpa only [U,Pi.zero_apply,Pi.one_apply] using
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
        (f := (0:Fin d → ℝ)) (g := (1:Fin d → ℝ)))
  have he : (2*Real.pi) • U = torusBox d := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ P.ne']
    change ((∀ i, 0 ≤ (2*Real.pi)⁻¹ * x i) ∧ ∀ i, (2*Real.pi)⁻¹*x i ≤ 1) ↔
      ((∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 2*Real.pi)
    simp only [← div_eq_inv_mul,le_div_iff₀ P,zero_mul,div_le_one P]
  rw [UnitAddTorus.integral_preimage (fun t : UnitAddTorus (Fin d) => F (representative t)) (0 : Fin d → ℝ)]
  simp only [Pi.zero_apply,zero_add]
  change ∫ x in V, F (representative (fun i => (x i:UnitAddCircle))) = _
  calc
    _ = ∫ x in V, F ((2*Real.pi) • x) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      intro x hx
      exact congrArg F (representative_coe x hx)
    _ = ∫ x in U, F ((2*Real.pi) • x) := by rw [Measure.restrict_congr_set ea]
    _ = _ := by
      rw [Measure.setIntegral_comp_smul volume F U P.ne',he]
      simp [Module.finrank_pi,abs_of_pos (inv_pos.mpr (pow_pos P _)),Algebra.smul_def]

theorem coeff_transport {d : ℕ} {ι : Type} (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
    UnitAddTorus.mFourierCoeff (fun t => (v (representative t) i : ℂ)) k =
       fourierCoeff v k i := by
  unfold UnitAddTorus.mFourierCoeff FourierNeuralOperator.fourierCoeff
  rw [← integral_transport (fun x => (v x i : ℂ)*fourierChar (-k) x)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  let x := (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t).val
  have h : (fun i => (x i : UnitAddCircle)) = t :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).symm_apply_apply t
  change (UnitAddTorus.mFourier (-k) t) * _ = _ * _
  rw [← h, char_scale]
  rw [h]
  exact mul_comm _ _
end AetherFourier
end

open MeasureTheory Filter Topology

namespace FourierNeuralOperator

theorem _root_.solution {d : ℕ} {ι : Type} [Fintype ι]
    (σ : ℝ → ℝ) (hσ : IsActivation σ) (s' : ℝ) (hs' : 0 ≤ s') (N : ℕ)
    (m : ℕ) (hm : s' < m) (hσm : ContDiff ℝ m σ)
    (K : Set (TorusFun d ι)) (hK : IsSobolevCompact s' K) (ε : ℝ) (hε : 0 < ε) :
    ∃ Nn : FNO d ι ι, Nn.depth = 1 ∧
      (∀ v, MemSobolev s' v → MemSobolev s' (Nn.eval σ v)) ∧
      ∀ v ∈ K, sobolevNorm s' (fourierProj N v - Nn.eval σ v) ≤ ENNReal.ofReal ε := by
  classical
  have hd : ∃ x, deriv σ x ≠ 0 := by
    by_contra! hz
    have hdiff : Differentiable ℝ σ := hσ.2.2.differentiable (by norm_num)
    exact hσ.1 ⟨Polynomial.C (σ 0), fun x => by
      simpa only [Polynomial.eval_C] using is_const_of_deriv_eq_zero hdiff hz x 0⟩
  have hmult {n : ℕ} (v : TorusFun d (Fin n)) :
      fourierMultiplier N (fun _ => 1) v = fourierProj N v := by
    ext x i
    simp [fourierMultiplier, fourierProj, Matrix.one_apply, ite_mul]
  by_cases he : K = ∅
  · refine ⟨{ lift := 0, depth := 1, modes := N, R := 0, Q := 0, W := 0,
              b := 0, P := 0, b_memL2 := fun _ i => Fin.elim0 i }, rfl, ?_, ?_⟩
    · intro v hv
      constructor
      · intro i
        simpa [FNO.eval, Matrix.mulVec, dotProduct] using
          (MemLp.zero (ε := ℝ) (μ := torusMeasure d) (p := 2))
      · simp [FNO.eval, Matrix.mulVec, dotProduct, sobolevNorm, fourierCoeff]
    · simp [he]
  · obtain ⟨a, ha⟩ := hd
    have realize (h : ℝ) : ∃ A : FNO d ι ι, A.depth = 1 ∧
        ∀ v x i, A.eval σ v x i =
          (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a) := by
      let n := Fintype.card ι
      let e : ι ≃ Fin n := Fintype.equivFin ι
      let R : Matrix (Fin (n+1)) ι ℝ := fun j i =>
        Fin.cases 0 (fun l => if e i = l then 1 else 0) j
      let c := (h * deriv σ a)⁻¹
      let Q : Matrix ι (Fin (n+1)) ℝ := fun i j =>
        Fin.cases (-c) (fun l => if l = e i then c else 0) j
      letI : IsFiniteMeasure (torusMeasure d) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      let A : FNO d ι ι := {
        lift := n+1, depth := 1, modes := N, R := R, Q := Q,
        W := 0, b := fun _ _ _ => a, P := fun _ _ => (h : ℂ) • 1,
        b_memL2 := fun _ _ => memLp_const a }
      have lift0 (v : TorusFun d ι) (x) : R.mulVec (v x) 0 = 0 := by
        simp [R, Matrix.mulVec, dotProduct]
      have lifts (v : TorusFun d ι) (x) (l : Fin n) :
          R.mulVec (v x) l.succ = v x (e.symm l) := by
        simp [R, Matrix.mulVec, dotProduct, ← Equiv.eq_symm_apply, ite_mul]
      have spec (w : TorusFun d (Fin (n+1))) (x) (j) :
          fourierMultiplier N (fun _ => (h : ℂ) • 1) w x j =
            h * fourierProj N w x j := by
        simp [fourierMultiplier, fourierProj, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, ite_mul, mul_assoc, ← Finset.mul_sum]
      refine ⟨A, rfl, fun v x i => ?_⟩
      let w : TorusFun d (Fin (n+1)) := fun y => R.mulVec (v y)
      have hz : fourierProj N w x 0 = 0 := by
        simp [fourierProj, fourierCoeff, w, lift0]
      have hi : fourierProj N w x (e i).succ = fourierProj N v x i := by
        simp [fourierProj, fourierCoeff, w, lifts]
      have layer (j : Fin (n+1)) : A.layer σ 0 w x j = σ (a + h * fourierProj N w x j) := by
        change σ ((0 : Matrix _ _ ℝ).mulVec (w x) j + a +
          fourierMultiplier N (fun _ => (h : ℂ) • 1) w x j) = _
        rw [spec]
        simp
      change Q.mulVec ((A.layer σ 0 w) x) i = _
      simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, ite_mul,
        layer, hz, hi, div_eq_mul_inv, c]
      <;> ring
    have projSmooth (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => fourierProj N v x i) := by
      unfold fourierProj fourierChar pairing
      apply Complex.reCLM.contDiff.comp
      have coeSmooth : ContDiff ℝ m ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      fun_prop
    have outputSmooth (h : ℝ) (v : TorusFun d ι) (i : ι) :
        ContDiff ℝ m (fun x => (σ (a + h * fourierProj N v x i) - σ a) /
          (h * deriv σ a)) := by
      exact ((hσm.comp (contDiff_const.add (contDiff_const.mul (projSmooth v i)))).sub
        contDiff_const).div_const _
    have outputL2 (h : ℝ) (v : TorusFun d ι) : MemL2 (fun x i =>
        (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a)) := by
      intro i
      have hc := (outputSmooth h v i).continuous
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
        ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
    have scalarApprox (B η : ℝ) (hB : 0 < B) (hη : 0 < η) :
        ∃ h : ℝ, 0 < h ∧ ∀ t : ℝ, |t| ≤ B →
          |(σ (a + h*t) - σ a) / (h * deriv σ a) - t| ≤ η := by
      let D := deriv σ a
      have hD : 0 < |D| := abs_pos.mpr ha
      have hdif := ((hσ.2.2.differentiable (by norm_num)) a).hasDerivAt
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
        (hdif.isLittleO.bound (show 0 < η * |D| / B by positivity))
      let h := r / (2 * B)
      have hh : 0 < h := by dsimp [h]; positivity
      refine ⟨h, hh, fun t ht => ?_⟩
      have hrad : h * B < r := by dsimp [h]; field_simp; nlinarith
      have hdist : dist (a + h*t) a < r := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hh.le) hrad
      have hb := hball hdist
      simp only [Real.norm_eq_abs, add_sub_cancel_left, smul_eq_mul] at hb
      change |(σ (a + h*t) - σ a) / (h * D) - t| ≤ η
      rw [div_sub' (mul_ne_zero hh.ne' ha), abs_div, abs_mul, abs_of_pos hh,
        div_le_iff₀ (mul_pos hh hD)]
      calc
        _ = |σ (a + h*t) - σ a - h*t*D| := by dsimp [D]; ring_nf
        _ ≤ η * |D| / B * |h*t| := hb
        _ ≤ η * |D| / B * (h*B) := by
          rw [abs_mul, abs_of_pos hh]; gcongr
        _ = _ := by field_simp <;> ring
    have coeffBound (v : TorusFun d ι) (k : Fin d → ℤ) (i : ι) :
        ENNReal.ofReal ((2 * Real.pi)^d / 2 * (1 + (∑ j, (k j : ℝ)^2)^s')) *
          (‖fourierCoeff v k i‖₊ : ENNReal)^2 ≤ (sobolevNorm s' v)^2 := by
      unfold sobolevNorm
      have sq (z : ENNReal) : (z ^ ((1 : ℝ)/2))^2 = z := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      rw [sq]
      apply le_trans _ (ENNReal.le_tsum k)
      exact mul_le_mul' (le_refl _) (Finset.single_le_sum (f := fun j =>
        (‖fourierCoeff v k j‖₊ : ENNReal)^2) (fun j _ => bot_le) (Finset.mem_univ i))
    let T : ℝ := 2 * Real.pi
    have hT : 0 < T := by dsimp [T]; positivity
    have intMode (l : ℤ) : (∫ x in Set.Icc (0 : ℝ) T,
        Complex.exp ((l : ℂ) * Complex.I * x)) = if l = 0 then (T : ℂ) else 0 := by
      rw [← setIntegral_congr_set (μ := volume) Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le hT.le]
      by_cases hl : l = 0
      · simp [hl]
      · rw [if_neg hl, integral_exp_mul_complex (mul_ne_zero
            (by exact_mod_cast hl) Complex.I_ne_zero)]
        have hx : (l : ℂ) * Complex.I * (T : ℂ) = l * (2 * Real.pi * Complex.I) := by
          dsimp [T]; push_cast; ring
        simp [hx, Complex.exp_int_mul_two_pi_mul_I]
    have boxMeasure : torusMeasure d = Measure.pi (fun _ : Fin d =>
        (volume : Measure ℝ).restrict (Set.Icc 0 T)) := by
      change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ))).restrict
        (Set.Icc (0 : Fin d → ℝ) (fun _ => T)) = _
      rw [← Set.pi_univ_Icc, Measure.restrict_pi_pi]
      rfl
    have intChar (k : Fin d → ℤ) : (∫ x in torusBox d, fourierChar k x) =
        if k = 0 then (T : ℂ)^d else 0 := by
      have hx (x : Fin d → ℝ) : fourierChar k x =
          ∏ j, Complex.exp ((k j : ℂ) * Complex.I * x j) := by
        unfold fourierChar pairing
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
        congr 1
        funext j
        congr 1
        ring
      simp_rw [hx]
      change (∫ x, _ ∂torusMeasure d) = _
      rw [boxMeasure, MeasureTheory.integral_fin_nat_prod_eq_prod
        (fun j (x : ℝ) => Complex.exp ((k j : ℂ) * Complex.I * x))]
      simp_rw [intMode]
      split_ifs with hk
      · simp [hk]
      · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by simpa [funext_iff] using hk
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    have ortho (k l : Fin d → ℤ) : (((T^d)⁻¹ : ℝ) : ℂ) *
        (∫ x in torusBox d, fourierChar k x * fourierChar (-l) x) =
          if k = l then 1 else 0 := by
      have hx (x) : fourierChar k x * fourierChar (-l) x = fourierChar (k-l) x := by
        unfold fourierChar pairing
        rw [← Complex.exp_add, ← add_mul]
        congr 2
        push_cast
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp
        ring
      simp_rw [hx]
      rw [intChar]
      by_cases heq : k = l
      · simp [heq, hT.ne']
      · simp [heq, sub_ne_zero.mpr heq]
    have periodicIntegral {p : ℕ} (j : Fin (p+1))
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1)) = 0 := by
      let F (i : Fin (p+1)) := if i = j then f else fun _ => (0 : ℂ)
      let D (i : Fin (p+1)) (x : Fin (p+1) → ℝ) :=
        if i = j then fderiv ℝ f x else 0
      have hc (i) : Continuous (F i) := by
        by_cases hi : i = j
        · simpa only [F, if_pos hi] using hf.continuous
        · simpa only [F, if_neg hi] using (continuous_const (y := (0 : ℂ)) : Continuous (fun _ : Fin (p+1) → ℝ => (0 : ℂ)))
      have hd' (i x) : HasFDerivAt (F i) (D i x) x := by
        by_cases hi : i = j
        · simpa [F,D,hi] using (hf.differentiable (by simp) x).hasFDerivAt
        · simpa only [F,D,if_neg hi] using (hasFDerivAt_const (0 : ℂ) x (𝕜 := ℝ))
      have hs (x) : (∑ i, D i x (Pi.single i 1)) = fderiv ℝ f x (Pi.single j 1) := by
        rw [Finset.sum_eq_single j] <;> simp_all [D]
      have H := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'
        (0 : Fin (p+1) → ℝ) (fun _ => T) (fun _ => hT.le) F D ∅
        Set.countable_empty (fun i => (hc i).continuousOn) (fun x _ i => hd' i x)
        (by simp_rw [hs]; exact ((hf.continuous_fderiv (by simp)).clm_apply
              continuous_const).continuousOn.integrableOn_compact isCompact_Icc)
      simp_rw [hs] at H
      refine H.trans (Finset.sum_eq_zero fun i _ => ?_)
      by_cases hi : i = j
      · subst i
        simp [F,hface]
      · simp [F,hi]
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
      inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
    have parsevalBox (v : TorusFun d ι) (i : ι)
        (f : UnitAddTorus (Fin d) → ℂ)
        (hf : MemLp f 2 volume)
        (heq : f =ᵐ[volume] fun t => (v (AetherFourier.representative t) i : ℂ)) :
        HasSum (fun k => ‖fourierCoeff v k i‖ ^ 2) (∫ t, ‖f t‖^2) := by
      let g := hf.toLp f
      have hg : (⇑g) =ᵐ[volume] f := hf.coeFn_toLp
      have hc (k) : UnitAddTorus.mFourierCoeff g k = fourierCoeff v k i := by
        rw [← AetherFourier.coeff_transport]
        apply integral_congr_ae
        filter_upwards [hg.trans heq] with t ht
        rw [ht]
      have h := UnitAddTorus.hasSum_sq_mFourierCoeff g
      simp_rw [hc] at h
      convert h using 1
      apply integral_congr_ae
      filter_upwards [hg] with t ht
      rw [ht]
    have weightBound (k : Fin d → ℤ) :
        1 + (∑ j, (k j : ℝ)^2)^s' ≤
          2 + (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by
      let q (j : Fin d) := (k j : ℝ)^2
      have hq (j) : 0 ≤ q j := sq_nonneg _
      have h1 : 1 ≤ (m : ℝ) := by
        exact_mod_cast (show 1 ≤ m by
          by_contra! H
          have : m = 0 := by omega
          simp [this] at hm
          linarith)
      have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ (f := q) h1
        (fun j _ => hq j)
      simp only [Finset.card_univ,Fintype.card_fin,Real.rpow_natCast] at hpow
      change 1 + (∑ j, q j)^s' ≤ 2 + _
      by_cases hsum : 1 ≤ ∑ j, q j
      · have h := Real.rpow_le_rpow_of_exponent_le hsum hm.le
        rw [Real.rpow_natCast] at h
        linarith
      · have h := Real.rpow_le_one (Finset.sum_nonneg fun j _ => hq j) (le_of_not_ge hsum) hs'
        have hn : 0 ≤ (d : ℝ)^((m : ℝ)-1) * ∑ j, ((k j : ℝ)^2)^m := by positivity
        linarith
    have parsevalContinuous (v : TorusFun d ι) (i : ι) (hv : Continuous (fun x => v x i)) :
        HasSum (fun k => ‖fourierCoeff v k i‖ ^ 2)
          (∫ t, ‖(v (AetherFourier.representative t) i : ℂ)‖^2) := by
      apply parsevalBox v i _ _ Filter.EventuallyEq.rfl
      obtain ⟨C,hC⟩ := (isCompact_Icc (α := Fin d → ℝ) (a := 0) (b := fun _ => T)).bddAbove_image
        (Complex.continuous_ofReal.comp hv).norm.continuousOn
      have hrep : Measurable (@AetherFourier.representative d) :=
        (measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ)).measurable).const_smul (2*Real.pi)
      apply MemLp.of_bound ((Complex.continuous_ofReal.comp hv).measurable.comp hrep).aestronglyMeasurable C
      apply Filter.Eventually.of_forall
      intro t
      apply hC
      apply Set.mem_image_of_mem
      let z := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t
      change 0 ≤ T • z.val ∧ T • z.val ≤ fun _ => T
      constructor
      · intro j
        exact mul_nonneg hT.le (z.property j).1.le
      · intro j
        exact mul_le_of_le_one_right hT.le (by simpa using (z.property j).2)
    have charFace {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ) (y : Fin p → ℝ) :
        fourierChar k (j.insertNth T y) = fourierChar k (j.insertNth 0 y) := by
      unfold fourierChar pairing
      rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove (fun i => (k i : ℝ) * j.insertNth (α := fun _ => ℝ) 0 y i) j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add,
        Complex.ofReal_add,add_mul,Complex.exp_add]
      have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
        dsimp [T]; push_cast; ring
      rw [h, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    have charDeriv {p : ℕ} (k : Fin p → ℤ) (j : Fin p) (x : Fin p → ℝ) :
        fderiv ℝ (fourierChar k) x (Pi.single j 1) =
          fourierChar k x * (k j : ℂ) * Complex.I := by
      let L : (Fin p → ℝ) →L[ℝ] ℝ := ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i
      have hL (z) : L z = pairing k z := by simp [L,pairing,ContinuousLinearMap.sum_apply]
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp x L.hasFDerivAt).mul_const Complex.I)
      have h' := ((Complex.hasDerivAt_exp ((L x : ℂ)*Complex.I)).hasFDerivAt.restrictScalars ℝ).comp x h
      have E : fourierChar k = fun z => Complex.exp ((L z : ℂ) * Complex.I) := by
        funext z; rw [hL]; rfl
      rw [E]
      refine (congrArg (fun l : (Fin p → ℝ) →L[ℝ] ℂ => l (Pi.single j 1)) h'.fderiv).trans ?_
      simp [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.sum_apply, Pi.single_apply,
        mul_ite, ite_mul]
      <;> ring
    have coeffDiff {p : ℕ} (j : Fin (p+1)) (k : Fin (p+1) → ℤ)
        (f : (Fin (p+1) → ℝ) → ℂ) (hf : ContDiff ℝ 1 f)
        (hface : ∀ y, f (j.insertNth T y) = f (j.insertNth 0 y)) :
        (∫ x in torusBox (p+1), fderiv ℝ f x (Pi.single j 1) * fourierChar (-k) x) =
          ((k j : ℂ) * Complex.I) * ∫ x in torusBox (p+1), f x * fourierChar (-k) x := by
      let e := fourierChar (-k)
      have he' : ContDiff ℝ 1 e := by
        unfold e fourierChar pairing
        have coeSmooth : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
        fun_prop
      have hp := periodicIntegral j (fun x => f x * e x) (hf.mul he') (fun y => by
        rw [hface y, show e (j.insertNth T y) = e (j.insertNth 0 y) from charFace j (-k) y])
      have heD (x) := charDeriv (-k) j x
      let c := (k j : ℂ) * Complex.I
      have hprod (x) : fderiv ℝ (fun y => f y * e y) x (Pi.single j 1) =
          fderiv ℝ f x (Pi.single j 1) * e x - c * (f x * e x) := by
        rw [fderiv_fun_mul (hf.differentiable (by simp) x) (he'.differentiable (by simp) x)]
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        change f x * fderiv ℝ (fourierChar (-k)) x _ + _ = _
        rw [heD]
        simp [e,c]
        ring
      have hA : Continuous (fun x => fderiv ℝ f x (Pi.single j 1) * e x) :=
        ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul he'.continuous
      have hB : Continuous (fun x => c * (f x * e x)) :=
        continuous_const.mul (hf.continuous.mul he'.continuous)
      simp_rw [hprod] at hp
      unfold torusBox at hp
      rw [integral_sub (hA.continuousOn.integrableOn_compact isCompact_Icc)
        (hB.continuousOn.integrableOn_compact isCompact_Icc), integral_const_mul] at hp
      exact sub_eq_zero.mp hp
    let D {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (x : Fin p → ℝ) :=
      fderiv ℝ f x (Pi.single j 1)
    have iterCoeff {p : ℕ} (j : Fin (p+1)) (r : ℕ)
        (f : (Fin (p+1) → ℝ) → ℝ) (hf : ContDiff ℝ r f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[r] f
        Continuous g ∧ ∀ k : Fin (p+1) → ℤ,
          (∫ x in torusBox (p+1), (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^r *
              ∫ x in torusBox (p+1), (f x : ℂ) * fourierChar (-k) x := by
      induction r generalizing f with
      | zero => exact ⟨hf.continuous,fun k => by simp⟩
      | succ r ih =>
        let u : Fin (p+1) → ℝ := Pi.single j 1
        let Df := fun x => fderiv ℝ f x u
        have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
        have hs : ContDiff ℝ r Df :=
          (hf.fderiv_right (by simp)).clm_apply contDiff_const
        have hD (x) : Df (x + Pi.single j T) = Df x := by
          unfold Df
          rw [← fderiv_comp_add_right, show (fun x => f (x + Pi.single j T)) = f from funext hper]
        obtain ⟨hg,hgk⟩ := ih Df hs hD
        simp only [Function.iterate_succ_apply]
        refine ⟨hg,fun k => ?_⟩
        change (∫ x in torusBox (p+1), (((D j)^[r] Df x : ℝ) : ℂ) * _) = _
        have hfce (y : Fin p → ℝ) :
            f (j.insertNth T y) = f (j.insertNth 0 y) := by
          convert hper (j.insertNth 0 y) using 2
          apply funext
          rw [Fin.forall_iff_succAbove j]
          simp [Pi.single_apply]
        have h := coeffDiff j k (fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp h1)
          (fun y => congrArg Complex.ofReal (hfce y))
        have hd (x) : fderiv ℝ (fun z => (f z : ℂ)) x u = (Df x : ℂ) := by
          exact congrArg (fun L : (Fin (p+1) → ℝ) →L[ℝ] ℂ => L u)
            ((Complex.ofRealCLM.hasFDerivAt.comp x (h1.differentiable (by simp) x).hasFDerivAt).fderiv)
        change (∫ x in torusBox (p+1), fderiv ℝ (fun z => (f z : ℂ)) x u * _) = _ at h
        simp_rw [hd] at h
        rw [hgk, h, pow_succ]; ring
    have hstep {p : ℕ} (j : Fin p) (f : (Fin p → ℝ) → ℝ) (hf : ContDiff ℝ m f)
        (hper : ∀ x, f (x + Pi.single j T) = f x) :
        let g := (D j)^[m] f
        Continuous g ∧ ∀ k : Fin p → ℤ,
          (∫ x in torusBox p, (g x : ℂ) * fourierChar (-k) x) =
            ((k j : ℂ) * Complex.I)^m *
              ∫ x in torusBox p, (f x : ℂ) * fourierChar (-k) x := by
      cases p with
      | zero => exact Fin.elim0 j
      | succ p => exact iterCoeff j m f hf hper
    have directionSum (v : TorusFun d ι) (i : ι) (j : Fin d) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        HasSum (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * ‖fourierCoeff v k i‖^2)
          (∫ t, ‖(((D j)^[m] (fun x => v x i) (AetherFourier.representative t) : ℝ) : ℂ)‖^2) := by
      let g := (D j)^[m] (fun x => v x i)
      obtain ⟨hg,hkg⟩ := hstep j _ hv (hp j)
      let w : TorusFun d ι := fun x _ => g x
      have hc (k) : fourierCoeff w k i = ((k j : ℂ)*Complex.I)^m * fourierCoeff v k i := by
        unfold fourierCoeff
        change _ * (∫ x in torusBox d, (((D j)^[m] (fun x => v x i) x : ℝ) : ℂ) * _) = _
        rw [hkg]
        ring
      apply (parsevalContinuous w i hg).congr_fun
      intro k
      rw [hc]
      have hsq (t : ℝ) : (|t|^m)^2 = (t^2)^m := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
      simp [norm_mul, norm_pow, mul_pow, hsq]
    have smoothSummable (v : TorusFun d ι) (i : ι) (hv : ContDiff ℝ m (fun x => v x i))
        (hp : ∀ j x, v (x + Pi.single j T) i = v x i) :
        Summable (fun k => (1 + (∑ j, (k j : ℝ)^2)^s') * ‖fourierCoeff v k i‖^2) := by
      let A (k : Fin d → ℤ) := ‖fourierCoeff v k i‖^2
      have h0 : Summable A := (parsevalContinuous v i hv.continuous).summable
      have hj (j : Fin d) : Summable (fun k : Fin d → ℤ => ((k j : ℝ)^2)^m * A k) :=
        (directionSum v i j hv hp).summable
      apply Summable.of_nonneg_of_le (fun k => by positivity)
        (fun k => mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _))
      have hfin := summable_sum (s := Finset.univ) (fun j _ => hj j)
      apply ((h0.mul_left 2).add (hfin.mul_left ((d : ℝ)^((m : ℝ)-1)))).congr
      intro k
      rw [← Finset.sum_mul]
      dsimp [A]
      ring
    have smoothMem (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i) : MemSobolev s' v := by
      constructor
      · intro i
        have hc := (hv i).continuous
        exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
          ((hc.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      let W (k : Fin d → ℤ) := 1 + (∑ j, (k j : ℝ)^2)^s'
      let S (k : Fin d → ℤ) := T^d / 2 * W k * ∑ i, ‖fourierCoeff v k i‖^2
      have hW (k) : 0 ≤ W k := by dsimp [W]; positivity
      have hsum : Summable S := by
        have H := summable_sum (s := Finset.univ) (fun i _ => smoothSummable v i (hv i) (hp i))
        apply (H.mul_left (T^d / 2)).congr
        intro k
        simp [S,W,Finset.mul_sum,mul_assoc]
      have hnon (k) : 0 ≤ S k := by dsimp [S]; positivity
      have hterm (k) : ENNReal.ofReal (T^d / 2 * W k) *
          ∑ i, (‖fourierCoeff v k i‖₊ : ENNReal)^2 = ENNReal.ofReal (S k) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hW k)), ENNReal.ofReal_sum_of_nonneg
          (fun i _ => sq_nonneg _)]
        simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] <;> rfl
      unfold sobolevNorm
      change (∑' k, ENNReal.ofReal (T^d / 2 * W k) * _) ^ ((1 : ℝ)/2) < ⊤
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hnon hsum]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have projPeriodic (j : Fin d) (x : Fin d → ℝ) (v : TorusFun d ι) (i : ι) :
        fourierProj N v (x + Pi.single j T) i = fourierProj N v x i := by
      have H (k : Fin d → ℤ) : fourierChar k (x + Pi.single j T) = fourierChar k x := by
        unfold fourierChar pairing
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add,
          add_mul, Complex.exp_add]
        have hs : (∑ l, (k l : ℝ) * (Pi.single j T : Fin d → ℝ) l) = k j * T := by
          simp [Pi.single_apply, mul_ite]
        rw [hs]
        have h : (((k j : ℝ) * T : ℝ) : ℂ) * Complex.I = k j * (2 * Real.pi * Complex.I) := by
          dsimp [T]; push_cast; ring
        rw [h,Complex.exp_int_mul_two_pi_mul_I,mul_one]
      unfold fourierProj
      simp_rw [H]
    have outputMem (h : ℝ) (v : TorusFun d ι) : MemSobolev s' (fun x i =>
        (σ (a + h * fourierProj N v x i) - σ a) / (h * deriv σ a)) :=
      smoothMem _ (outputSmooth h v) (fun i j x => by rw [projPeriodic])
    letI : IsFiniteMeasure (torusMeasure d) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    have coeffSub (v w : TorusFun d ι) (hv : MemL2 v) (hw : MemL2 w) (k) (i) :
        fourierCoeff (v-w) k i = fourierCoeff v k i - fourierCoeff w k i := by
      have hc : Continuous (fourierChar (-k)) := by unfold fourierChar pairing; fun_prop
      have hi (u : TorusFun d ι) (hu : MemL2 u) : Integrable
          (fun x => (u x i : ℂ) * fourierChar (-k) x) (torusMeasure d) :=
        ((hu i).integrable (by norm_num)).ofReal.mul_bdd hc.aestronglyMeasurable
          (c := 1) (ae_of_all _ fun x => by simp [fourierChar,Complex.norm_exp_ofReal_mul_I])
      unfold fourierCoeff
      simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]
      rw [integral_sub (hi v hv) (hi w hw),mul_sub]
    let C := ↥(freqBox d N) → ι → ℂ
    let c : TorusFun d ι → C := fun v k i => fourierCoeff v k.val i
    have compactCoeffs : IsCompact (c '' K) := by
      apply isCompact_iff_isSeqCompact.2
      intro u hu
      choose v hv hc using hu
      obtain ⟨w,hw,φ,hφ,hlim⟩ := hK.2 v hv
      refine ⟨c w,⟨w,hw,rfl⟩,φ,hφ,?_⟩
      apply tendsto_pi_nhds.2
      intro k
      apply tendsto_pi_nhds.2
      intro i
      apply Metric.tendsto_nhds.2
      intro δ hδ
      let W := T^d / 2 * (1 + (∑ j, (k.val j : ℝ)^2)^s')
      have hW : 0 < W := by dsimp [W]; positivity
      have H := hlim.eventually_lt_const (show (0 : ENNReal) < ENNReal.ofReal (Real.sqrt W * δ)
        from ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.2 hW) hδ))
      filter_upwards [H] with n hn
      rw [Function.comp_apply, ← hc (φ n), dist_eq_norm]
      change ‖fourierCoeff (v (φ n)) k.val i - fourierCoeff w k.val i‖ < δ
      rw [← coeffSub _ _ (hK.1 _ (hv _)).1 (hK.1 _ hw).1]
      let z := fourierCoeff (v (φ n) - w) k.val i
      change ‖z‖ < δ
      have hh := (coeffBound (v (φ n)-w) k.val i).trans_lt (show _ ^ (2:ℕ) < ENNReal.ofReal (Real.sqrt W * δ)^2 by
        simpa only [ENNReal.rpow_natCast] using ENNReal.rpow_lt_rpow hn (show 0 < ((2:ℕ):ℝ) by norm_num))
      change ENNReal.ofReal W * (‖z‖₊ : ENNReal)^2 < _ at hh
      rw [show (‖z‖₊ : ENNReal) = ENNReal.ofReal ‖z‖ from (ofReal_norm z).symm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hW.le,
        ← ENNReal.ofReal_pow (mul_pos (Real.sqrt_pos.2 hW) hδ).le] at hh
      have h := ENNReal.ofReal_lt_ofReal_iff'.mp hh
      rw [mul_pow, Real.sq_sqrt hW.le] at h
      have hs := lt_of_mul_lt_mul_left h.1 hW.le
      nlinarith [norm_nonneg z]
    let poly (z : C) (x : Fin d → ℝ) (i : ι) :=
      (∑ k : ↥(freqBox d N), z k i * fourierChar k.val x).re
    have poly_eq (v : TorusFun d ι) (x i) : poly (c v) x i = fourierProj N v x i := by
      unfold poly c fourierProj
      exact congrArg Complex.re (Finset.sum_coe_sort (freqBox d N) (fun k => fourierCoeff v k i * fourierChar k x))
    have polySmooth (i : ι) : ContDiff ℝ ⊤ (fun y : C × (Fin d → ℝ) => poly y.1 y.2 i) := by
      unfold poly fourierChar pairing
      apply Complex.reCLM.contDiff.comp
      have coeSmooth : ContDiff ℝ ⊤ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
      fun_prop
    let err (h : ℝ) (z : C) (x : Fin d → ℝ) (i : ι) :=
      poly z x i - (σ (a + h * poly z x i) - σ a) / (h * deriv σ a)
    have gradError (h : ℝ) (hh : h ≠ 0) (z : C) (x u : Fin d → ℝ) (i : ι) :
        fderiv ℝ (fun y => err h z y i) x u =
          (1 - deriv σ (a+h*poly z x i) / deriv σ a) * fderiv ℝ (fun y => poly z y i) x u := by
      let f := fun y => poly z y i
      have hf : DifferentiableAt ℝ f x :=
        ((polySmooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
      have hσ' := ((hσ.2.2.differentiable (by norm_num)) (a + h * f x)).hasDerivAt
      have hinner := ((hf.hasFDerivAt.const_mul h).const_add a)
      have hout := ((hσ'.comp_hasFDerivAt x hinner).sub_const (σ a)).mul_const (h * deriv σ a)⁻¹
      have hd := (hf.hasFDerivAt.sub hout).fderiv
      simp only [err,div_eq_mul_inv]
      apply (congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ => L u) hd).trans
      simp [f, smul_eq_mul, div_eq_mul_inv,hh,ha]
      field_simp [hh,ha] <;> ring
    let U := (d : ℝ)^((m : ℝ)-1)
    let V := T^d / 2
    have hu : 0 ≤ U := by dsimp [U]; positivity
    have hv0 : 0 ≤ V := by dsimp [V]; positivity
    have repIn (t : UnitAddTorus (Fin d)) : AetherFourier.representative t ∈ torusBox d := by
      let z := UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) t
      change 0 ≤ T • z.val ∧ T • z.val ≤ fun _ => T
      exact ⟨fun j => mul_nonneg hT.le (z.property j).1.le,
        fun j => mul_le_of_le_one_right hT.le (by simpa using (z.property j).2)⟩
    have energyBound (v : TorusFun d ι) (hv : ∀ i, ContDiff ℝ m (fun x => v x i))
        (hp : ∀ i j x, v (x + Pi.single j T) i = v x i)
        (b : ℝ) (hb : 0 ≤ b)
        (h0 : ∀ i x, x ∈ torusBox d → |v x i| ≤ b)
        (hm' : ∀ i j x, x ∈ torusBox d → |(D j)^[m] (fun x => v x i) x| ≤ b) :
        sobolevNorm s' v ≤
          (ENNReal.ofReal (V * (Fintype.card ι : ℝ) * (2 + U*d) * b^2)) ^ ((1 : ℝ)/2) := by
      let A (k : Fin d → ℤ) (i : ι) := ‖fourierCoeff v k i‖^2
      let W (k : Fin d → ℤ) := 1 + (∑ j, (k j : ℝ)^2)^s'
      have H (f : (Fin d → ℝ) → ℝ) (hb' : ∀ x ∈ torusBox d, |f x| ≤ b) :
          (∫ t : UnitAddTorus (Fin d), ‖(f (AetherFourier.representative t) : ℂ)‖^2) ≤ b^2 := by
        apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (integrable_const (b^2)) (ae_of_all _ fun t => ?_)) (by simp)
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hb' _ (repIn t)) 2
      have hi (i : ι) : (∑' k, W k * A k i) ≤ (2 + U*d)*b^2 := by
        have S := parsevalContinuous v i (hv i).continuous
        have M (j : Fin d) := directionSum v i j (hv i) (hp i)
        have F := hasSum_sum (s := Finset.univ) (fun j _ => M j)
        have B := (S.mul_left 2).add (F.mul_left U)
        refine (hasSum_le (fun k => ?_) (smoothSummable v i (hv i) (hp i)).hasSum B).trans ?_
        · rw [← Finset.sum_mul]
          calc
            _ ≤ (2 + U * ∑ j, ((k j : ℝ)^2)^m) * ‖fourierCoeff v k i‖^2 :=
              mul_le_mul_of_nonneg_right (weightBound k) (sq_nonneg _)
            _ = _ := by ring
        · have hzero := H _ (h0 i)
          have hfin := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) => H _ (hm' i j))
          simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hfin
          nlinarith [mul_le_mul_of_nonneg_left hfin hu]
      have Ss (i : ι) : Summable (fun k => W k * A k i) := smoothSummable v i (hv i) (hp i)
      have SS := hasSum_sum (s := Finset.univ) (fun i _ => (Ss i).hasSum)
      have SV := SS.mul_left V
      unfold sobolevNorm
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      calc
        _ = ∑' k, ENNReal.ofReal (V * ∑ i, W k * A k i) := by
          congr 1; funext k
          rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hv0 (by dsimp [W]; positivity)),
            ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
          simp only [A, ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]; rfl
        _ = ENNReal.ofReal (V * ∑ i, ∑' k, W k * A k i) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by dsimp [W,A]; positivity) SV.summable,SV.tsum_eq]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hf := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hi i)
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hf
          exact (mul_le_mul_of_nonneg_left hf hv0).trans_eq (by ring)
    let X := Fin d → ℝ
    let Y := (ℝ × C) × X
    have partialSmooth {r : ℕ} (F : Y → ℝ) (hF : ContDiff ℝ (r+1 : ℕ) F) (j : Fin d) :
        ContDiff ℝ r (fun y : Y => D j (fun x => F (y.1,x)) y.2) := by
      let f := fun (y : Y) (x : X) => F (y.1,x)
      have hf : ContDiff ℝ (r+1 : ℕ) (Function.uncurry f) :=
        hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
      exact (hf.fderiv (f := f) contDiff_snd (by simp)).clm_apply contDiff_const
    have jets (j : Fin d) (r : ℕ) (F : Y → ℝ) (hF : ContDiff ℝ r F)
        (hzero : ∀ z x, F ((0,z),x) = 0) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h z x, G ((h,z),x) = (D j)^[r] (fun y => F ((h,z),y)) x := by
      induction r generalizing F with
      | zero => exact ⟨F,hF.continuous,hzero,fun _ _ _ => rfl⟩
      | succ r ih =>
        let F' := fun y : Y => D j (fun x => F (y.1,x)) y.2
        have hz (z x) : F' ((0,z),x) = 0 := by
          dsimp only [F',D]
          simp_rw [hzero]
          simp
        obtain ⟨G,hG,hg0,hg⟩ := ih F' (partialSmooth F hF j) hz
        exact ⟨G,hG,hg0,fun h z x => by rw [hg,Function.iterate_succ_apply]⟩
    have derivFamily (j : Fin d) (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = (D j)^[m] (fun y => err h z y i) x := by
      obtain ⟨r,hr⟩ : ∃ r, m = r+1 := by
        cases m with
        | zero => norm_num at hm; linarith
        | succ n => exact ⟨n,rfl⟩
      let F (y : Y) := (1 - deriv σ (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a) *
        D j (fun x => poly y.1.2 x i) y.2
      have P : ContDiff ℝ (r+1 : ℕ) (fun y : Y => poly y.1.2 y.2 i) :=
        ((polySmooth i).of_le le_top).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
      have S : ContDiff ℝ r (deriv σ) := (contDiff_succ_iff_deriv.mp (by simpa [hr] using hσm : ContDiff ℝ (↑r+1) σ)).2.2
      have hF : ContDiff ℝ r F := by
        apply ContDiff.mul _ (partialSmooth _ P j)
        apply contDiff_const.sub
        apply ContDiff.div_const
        exact S.comp (contDiff_const.add ((contDiff_fst.comp contDiff_fst).mul (P.of_le (by simp))))
      obtain ⟨G,hG,hg0,hg⟩ := jets j r F hF (by simp [F,ha])
      refine ⟨G,hG,hg0,fun h hh z x => ?_⟩
      rw [hg,hr,Function.iterate_succ_apply]
      apply congrArg (fun f => (D j)^[r] f x)
      funext y
      exact (gradError h hh z y (Pi.single j 1) i).symm
    have zeroFamily (i : ι) :
        ∃ G : Y → ℝ, Continuous G ∧ (∀ z x, G ((0,z),x) = 0) ∧
          ∀ h ≠ 0, ∀ z x, G ((h,z),x) = err h z x i := by
      let F (y : Y) := poly y.1.2 y.2 i * (1 - dslope σ a (a + y.1.1 * poly y.1.2 y.2 i) / deriv σ a)
      have hc : Continuous (dslope σ a) := by
        apply continuous_iff_continuousAt.2
        intro x
        rcases eq_or_ne x a with rfl | hn
        · exact continuousAt_dslope_same.2 (hσ.2.2.differentiable (by norm_num) _)
        · exact (continuousAt_dslope_of_ne hn).2 hσ.2.2.continuous.continuousAt
      have P : Continuous (fun y : Y => poly y.1.2 y.2 i) :=
        (polySmooth i).continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
      refine ⟨F, P.mul (continuous_const.sub ((hc.comp (continuous_const.add
        ((continuous_fst.comp continuous_fst).mul P))).div_const _)),by simp [F,ha],?_⟩
      intro h hh z x
      have H := sub_smul_dslope σ a (a + h * poly z x i)
      simp only [add_sub_cancel_left, smul_eq_mul] at H
      dsimp [err,F]
      field_simp [hh,ha]
      rw [mul_comm h (poly z x i)] at H
      linarith
    let L := V * (Fintype.card ι : ℝ) * (2 + U*d)
    have hL : 0 ≤ L := by dsimp [L]; positivity
    let b := ε / (Real.sqrt L + 1)
    have hb : 0 < b := by dsimp [b]; positivity
    have hsmall : (ENNReal.ofReal (L*b^2))^((1 : ℝ)/2) ≤ ENNReal.ofReal ε := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        ← Real.sqrt_eq_rpow,Real.sqrt_mul hL,Real.sqrt_sq hb.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp [b]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have uniform (G : Y → ℝ) (hG : Continuous G) (hzero : ∀ z x, G ((0,z),x) = 0) :
        ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z ∈ c '' K, ∀ x ∈ torusBox d, |G ((h,z),x)| ≤ b := by
      let B := (c '' K) ×ˢ torusBox d
      have hB : IsCompact B := compactCoeffs.prod isCompact_Icc
      letI : CompactSpace B := isCompact_iff_compactSpace.1 hB
      let F := fun (h : ℝ) (y : B) => G ((h,y.val.1),y.val.2)
      have hf : Continuous (Function.uncurry F) := by
        apply hG.comp
        exact (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp
          continuous_snd))).prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      filter_upwards [Metric.tendstoUniformly_iff.mp (Continuous.tendstoUniformly F hf 0) b hb] with h hh
      intro z hz x hx
      have H := hh (⟨(z,x),hz,hx⟩ : B)
      simpa [F,hzero,Real.dist_eq] using H.le
    choose G hG hz hg using zeroFamily
    choose J hJ hj0 hj using derivFamily
    have Ez := Filter.eventually_all.2 (fun i => uniform (G i) (hG i) (hz i))
    have Ej := Filter.eventually_all.2 (fun j => Filter.eventually_all.2
      (fun i => uniform (J j i) (hJ j i) (hj0 j i)))
    have posE : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,h0,hj'⟩ := (Filter.Eventually.and posE
      ((Ez.and Ej).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨A,hA,hev⟩ := realize h
    have heval (v) : A.eval σ v = fun x i =>
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := funext fun x => funext (hev v x)
    refine ⟨A,hA,fun v _ => heval v ▸ outputMem h v,fun v hv => ?_⟩
    let e : TorusFun d ι := fun x i => err h (c v) x i
    have he (x i) : e x i = fourierProj N v x i -
        (σ (a+h*fourierProj N v x i)-σ a)/(h*deriv σ a) := by simp [e,err,poly_eq]
    have hefun : fourierProj N v - A.eval σ v = e := by
      funext x i; rw [he,Pi.sub_apply,Pi.sub_apply,hev]
    rw [hefun]
    refine (energyBound e (fun i => ?_) (fun i j x => ?_) b hb.le (fun i x hx => ?_)
      (fun i j x hx => ?_)).trans hsmall
    · simpa only [show (fun x => e x i) = _ from funext (fun x => he x i)] using
        (projSmooth v i).sub (outputSmooth h v i)
    · simp only [he,projPeriodic]
    · simpa only [hg i h hh.ne' (c v) x, e] using h0 i (c v) ⟨v,hv,rfl⟩ x hx
    · simpa only [hj j i h hh.ne' (c v) x, e] using hj' j i (c v) ⟨v,hv,rfl⟩ x hx

end FourierNeuralOperator
