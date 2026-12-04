-- Prove2me | solution 1 for forwardExponentialTailFromExtendedBlackwellV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:30:26.166378+00:00
-- url     : https://prove2.me/submissions/9b9be41f-1f57-4196-84ae-6c7ec56fa536

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

private theorem shiftedExpNonnegativeTailLayerCake
    (V : Measure ℝ) [SFinite V] (ν x : ℝ) (hν : 0 < ν) :
    (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-ν*(y-x))) ∂V) =
      ∫⁻ s in Ici 0, ENNReal.ofReal (ν * Real.exp (-ν*s)) * V (Ioc x (x+s)) ∂volume := by
  let E (s : ℝ) := ENNReal.ofReal (ν * Real.exp (-ν*s))
  let W := volume.restrict (Ici (0:ℝ))
  let f (s y : ℝ) := if y ∈ Ioc x (x+s) then E s else 0
  have hE : Measurable E := by unfold E; fun_prop
  have hf : Measurable (uncurry f) := by
    have hm : MeasurableSet {z : ℝ × ℝ | z.2 ∈ Ioc x (x+z.1)} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.add measurable_fst))
    exact Measurable.ite hm (hE.comp measurable_fst) measurable_const
  have hR (s : ℝ) : (∫⁻ y, f s y ∂V) = E s * V (Ioc x (x+s)) := by
    have h : f s = (Ioc x (x+s)).indicator (fun _ => E s) := by
      funext y
      by_cases h : y ∈ Ioc x (x+s)
      · simp only [f,if_pos h,indicator_of_mem h]
      · simp only [f,if_neg h,indicator_of_notMem h]
    rw [h,lintegral_indicator measurableSet_Ioc,lintegral_const,Measure.restrict_apply_univ]
  have hEint (a : ℝ) : (∫⁻ s in Ici a, E s ∂volume) = ENNReal.ofReal (Real.exp (-ν*a)) := by
    have hi : IntegrableOn (fun s : ℝ => Real.exp (-ν*s)) (Ioi a) :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hν) a
    have hi' : IntegrableOn (fun s : ℝ => ν * Real.exp (-ν*s)) (Ici a) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (hi.const_mul _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi'
      (Eventually.of_forall fun _ => mul_nonneg hν.le (Real.exp_nonneg _)),
      integral_Ici_eq_integral_Ioi,integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hν)]
    congr 1
    field_simp [hν.ne']
  have hL (y : ℝ) :
      (∫⁻ s, f s y ∂W) =
        (Ioi x).indicator (fun y => ENNReal.ofReal (Real.exp (-ν*(y-x)))) y := by
    by_cases hy : x < y
    · rw [indicator_of_mem (show y ∈ Ioi x from hy)]
      have he : (fun s => f s y) = (Ici (y-x)).indicator E := by
        funext s
        have hs : y ∈ Ioc x (x+s) ↔ s ∈ Ici (y-x) :=
          ⟨fun h => (show y-x ≤ s by linarith [h.2]),fun h => ⟨hy,by
            have hh : y-x ≤ s := h
            linarith⟩⟩
        by_cases hh : s ∈ Ici (y-x)
        · simp only [f,indicator_of_mem hh,if_pos (hs.mpr hh)]
        · simp only [f,indicator_of_notMem hh,if_neg (fun hy => hh (hs.mp hy))]
      rw [he,lintegral_indicator measurableSet_Ici,show W = volume.restrict (Ici 0) from rfl,
        Measure.restrict_restrict measurableSet_Ici,
        inter_eq_left.mpr (Ici_subset_Ici.mpr (sub_nonneg.mpr hy.le)),hEint]
    · rw [indicator_of_notMem (show y ∉ Ioi x from hy)]
      have he (s : ℝ) : f s y = 0 := if_neg (fun h => hy h.1)
      simp only [he,lintegral_zero]
  calc
    _ = ∫⁻ y, (Ioi x).indicator (fun y => ENNReal.ofReal (Real.exp (-ν*(y-x)))) y ∂V :=
      (lintegral_indicator measurableSet_Ioi _).symm
    _ = ∫⁻ y, ∫⁻ s, f s y ∂W ∂V := lintegral_congr (fun y => (hL y).symm)
    _ = ∫⁻ s, ∫⁻ y, f s y ∂V ∂W := (lintegral_lintegral_swap hf.aemeasurable).symm
    _ = _ := lintegral_congr hR


theorem solution
    (V : Measure ℝ) (c : ENNReal) (hc : 0 < c)
    (hLocal : ∀ x y : ℝ, V (Ioc x y) ≠ ⊤)
    (hBlackwell : ∀ l : ℝ, 0 < l →
      Tendsto (fun x => (V (Ioc x (x+l))).toReal) atTop (𝓝 ((ENNReal.ofReal l / c).toReal)))
    (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun x : ℝ => (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-ν*(y-x))) ∂V).toReal)
      atTop (𝓝 ((1 / (ENNReal.ofReal ν * c)).toReal)) := by
  letI : IsLocallyFiniteMeasure V := ⟨fun x =>
    ⟨Ioc (x-1) (x+1),Ioc_mem_nhds (by linarith) (by linarith),lt_top_iff_ne_top.mpr (hLocal _ _)⟩⟩
  let A (x s : ℝ) := (V (Ioc x (x+s))).toReal
  let E (s : ℝ) := ν * Real.exp (-ν*s)
  let C := (c⁻¹).toReal
  let W := volume.restrict (Ici (0:ℝ))
  have hE (s : ℝ) : 0 ≤ E s := mul_nonneg hν.le (Real.exp_nonneg _)
  have hME : Measurable E := by unfold E; fun_prop
  have hA (x : ℝ) : Monotone (A x) := fun a b hab =>
    ENNReal.toReal_mono (hLocal _ _) (measure_mono (Ioc_subset_Ioc_right (add_le_add_right hab x)))
  have hBW (l : ℝ) (hl : 0 < l) : Tendsto (fun x => A x l) atTop (𝓝 (l*C)) := by
    simpa only [A,C, div_eq_mul_inv, ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le] using hBlackwell l hl
  let M := C+1
  have hM : 0 ≤ M := by dsimp [M,C]; positivity
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((hBW 1 zero_lt_one).eventually
    (Iio_mem_nhds (show 1*C < M by change 1*C < C+1; linarith)))
  have hNat (x : ℝ) (hx : R ≤ x) : ∀ n : ℕ, A x n ≤ M*n := by
    intro n
    induction n with
    | zero => simp [A]
    | succ n hn =>
      have he : Ioc x (x+(n.succ : ℝ)) =
          Ioc x (x+n) ∪ Ioc (x+n) ((x+n)+1) := by
        rw [Nat.cast_succ,← add_assoc,Ioc_union_Ioc_eq_Ioc (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)]
      have hD : Disjoint (Ioc x (x+n)) (Ioc (x+n) ((x+n)+1)) :=
        Set.disjoint_left.mpr (fun _ h₁ h₂ => h₁.2.not_gt h₂.1)
      simp only [A] at hn ⊢
      rw [he,measure_union hD measurableSet_Ioc,ENNReal.toReal_add (hLocal _ _) (hLocal _ _),Nat.cast_succ,mul_add,mul_one]
      exact add_le_add hn ((hR _ (by linarith : R ≤ x+n)).le)
  have hBound (x s : ℝ) (hx : R ≤ x) (hs : 0 ≤ s) : A x s ≤ M*(s+1) :=
    ((hA x (Nat.le_ceil s)).trans (hNat x hx _)).trans
      (mul_le_mul_of_nonneg_left ((Nat.ceil_lt_add_one hs).le) hM)
  let K := max 1 (2/ν)
  have hK : 0 ≤ K := le_trans zero_le_one (le_max_left (1:ℝ) _)
  have hDom (s : ℝ) (hs : 0 ≤ s) : E s * (M*(s+1)) ≤ (ν*M*K)*Real.exp (-(ν/2)*s) := by
    have hKu : 2/ν ≤ K := le_max_right _ _
    have h1 : 1 ≤ K := le_max_left _ _
    have h1' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hν).mp hKu) hs
    have hlin : s+1 ≤ K * (ν/2*s+1) := by nlinarith
    have hs' : s+1 ≤ K * Real.exp (ν/2*s) := hlin.trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ν/2*s)]) hK)
    calc
      E s * (M*(s+1)) ≤ E s * (M*(K*Real.exp (ν/2*s))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs' hM) (hE s)
      _ = _ := by
        unfold E
        rw [show ν * Real.exp (-ν*s) * (M*(K*Real.exp (ν/2*s))) =
          (ν*M*K)*(Real.exp (-ν*s)*Real.exp (ν/2*s)) by ring,← Real.exp_add]
        congr 2
        ring
  let bound (s : ℝ) := (ν*M*K)*Real.exp (-(ν/2)*s)
  have hBInt : Integrable bound W :=
    ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (a := -(ν/2)) (by linarith) 0)).const_mul _
  have hMulAe (x : ℝ) : AEStronglyMeasurable (fun s => E s * A x s) W :=
    (hME.mul (hA x).measurable).aestronglyMeasurable
  have hMulNorm : ∀ᶠ x : ℝ in atTop, ∀ᵐ s ∂W, ‖E s * A x s‖ ≤ bound s := by
    filter_upwards [eventually_ge_atTop R] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ici (μ := volume)] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hE s) ENNReal.toReal_nonneg)]
    exact (mul_le_mul_of_nonneg_left (hBound x s hx hs) (hE s)).trans (hDom s hs)
  have hAlim : ∀ᵐ s ∂W, Tendsto (fun x => E s * A x s) atTop (𝓝 (E s * (s*C))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici (μ := volume)] with s hs
    by_cases hp : 0 < s
    · exact (tendsto_const_nhds (x := E s)).mul (hBW s hp)
    · have he : s = 0 := le_antisymm (le_of_not_gt hp) hs
      subst s
      simp only [A,add_zero,Ioc_self,measure_empty,ENNReal.toReal_zero,zero_mul,mul_zero]
      exact tendsto_const_nhds
  have hD := tendsto_integral_filter_of_dominated_convergence (μ := W) (F := fun x s => E s*A x s)
    (f := fun s => E s*(s*C)) (l := atTop) bound (Eventually.of_forall hMulAe) hMulNorm hBInt hAlim
  have hRepr (x : ℝ) :
      (∫⁻ y in Ioi x, ENNReal.ofReal (Real.exp (-ν*(y-x))) ∂V).toReal =
        (∫ s, E s*A x s ∂W) := by
    rw [shiftedExpNonnegativeTailLayerCake V ν x hν,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun s => mul_nonneg (hE s) ENNReal.toReal_nonneg)) (hMulAe x)]
    congr 1
    apply lintegral_congr
    intro s
    change ENNReal.ofReal (E s) * V (Ioc x (x+s)) = ENNReal.ofReal (E s*A x s)
    rw [ENNReal.ofReal_mul (hE s),ENNReal.ofReal_toReal (hLocal _ _)]
  have hEval : (∫ s, E s*(s*C) ∂W) = (1 / (ENNReal.ofReal ν * c)).toReal := by
    have he (s : ℝ) : E s*(s*C) = (ν*C)*(s*Real.exp (-ν*s)) := by unfold E; ring
    simp_rw [he]
    have hm : (∫ s in Ioi (0:ℝ), s * Real.exp (-ν*s)) = (1/ν)^(2:ℝ) := by
      simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,neg_mul,Real.rpow_natCast,Real.Gamma_two,mul_one]
        using Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2:ℝ)) (by positivity) hν
    rw [show W = volume.restrict (Ici 0) from rfl, integral_Ici_eq_integral_Ioi,integral_const_mul,hm]
    rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl,Real.rpow_natCast,
      ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_mul,ENNReal.toReal_ofReal hν.le]
    simp only [C,ENNReal.toReal_inv]
    by_cases hh : c.toReal = 0
    · simp [hh]
    · field_simp [hν.ne',hh]
  rw [hEval] at hD
  exact hD.congr (fun x => (hRepr x).symm)
