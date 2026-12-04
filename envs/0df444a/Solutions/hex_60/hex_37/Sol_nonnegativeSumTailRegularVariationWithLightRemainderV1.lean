-- Prove2me | solution 1 for nonnegativeSumTailRegularVariationWithLightRemainderV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:28:58.361793+00:00
-- url     : https://prove2.me/submissions/795ffb1b-b8c5-4fa1-9143-b0e674bd252a

import Theorems.hex_8e.hex_8d.Thm_Kyprianou_Ch07_regularlyVaryingAtInfinity_of_tendsto_ratio_one
import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open Filter Set
open scoped Topology
set_option autoImplicit false

private theorem monotoneRegularVariationPolynomialLowerBoundV1
    (R : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x) :
    ∃ (k : Nat) (C : Real), 0 < C ∧ ∀ᶠ x : Real in atTop, C ≤ R x * x ^ k := by
  classical
  obtain ⟨hP,hscale⟩ := hR
  let c : Real := (2:Real)^rho / 2
  have hpow : 0 < (2:Real)^rho := Real.rpow_pos_of_pos (by norm_num) _
  have hc : 0 < c := div_pos hpow (by norm_num)
  have hlt : c < (2:Real)^rho := by dsimp [c]; linarith
  have hE := (hscale 2 (by norm_num)).eventually (Ioi_mem_nhds hlt)
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp hE
  let T := max T₀ 1
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt c⁻¹ (show (1:Real)<2 by norm_num)
  have hkC : 1 ≤ (2:Real)^k * c := ((inv_le_iff_one_le_mul₀ hc).mp hk.le)
  let Q (x : Real) := R x * x^k
  have hStep (x : Real) (hx : T ≤ x) : Q x ≤ Q (2*x) := by
    have hxp : 0 < x := hT.trans_le hx
    have hr := hT₀ x ((le_max_left _ _).trans hx)
    have hr' : c * R x ≤ R (2*x) := ((lt_div_iff₀ (hP x hxp)).mp hr).le
    have hp : 0 ≤ Q x := mul_nonneg (hP x hxp).le (pow_nonneg hxp.le _)
    calc
      Q x = 1 * Q x := by simp
      _ ≤ ((2:Real)^k*c) * Q x := mul_le_mul_of_nonneg_right hkC hp
      _ = (c * R x) * (2*x)^k := by dsimp [Q]; rw [mul_pow]; ring
      _ ≤ Q (2*x) := mul_le_mul_of_nonneg_right hr' (pow_nonneg (by positivity) _)
  let u (n : Nat) := T * (2:Real)^n
  have huT (n : Nat) : T ≤ u n := by
    dsimp [u]
    exact le_mul_of_one_le_right hT.le (one_le_pow₀ (by norm_num))
  have hqu (n : Nat) : Q T ≤ Q (u n) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hs : u (n+1) = 2*u n := by simp only [u,pow_succ]; ring
      rw [hs]
      exact ih.trans (hStep (u n) (huT n))
  refine ⟨k,Q T / (2:Real)^k,div_pos (mul_pos (hP T hT) (pow_pos hT _)) (by positivity),?_⟩
  filter_upwards [eventually_gt_atTop T] with x hx
  have hxp : 0 < x := hT.trans hx
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (x/T) (show (1:Real)<2 by norm_num)
  have hex : ∃ n, x ≤ u n := by
    refine ⟨m,?_⟩
    simpa [u,mul_comm] using (div_le_iff₀ hT).mp hm.le
  let n := Nat.find hex
  have hun : x ≤ u n := Nat.find_spec hex
  have hn : n ≠ 0 := by
    intro he
    have hc : x ≤ T := by simpa [he,u] using hun
    exact (not_le_of_gt hx) hc
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hix : u i < x := by
    apply lt_of_not_ge
    apply Nat.find_min hex
    change i < n
    omega
  have hub : u n ≤ 2*x := by
    rw [hi]
    change T * (2:Real)^(i+1) ≤ 2*x
    rw [pow_succ,← mul_assoc]
    nlinarith [show u i = T * (2:Real)^i from rfl]
  have hmul : Q T ≤ (R x * x^k) * (2:Real)^k := by
    calc
      Q T ≤ Q (u n) := hqu n
      _ ≤ R x * (2*x)^k := by
        apply mul_le_mul (hMon x (u n) hxp hun)
          (pow_le_pow_left₀ (hT.le.trans (huT n)) hub k)
        · positivity
        · exact (hP x hxp).le
      _ = _ := by rw [mul_pow]; ring
  exact (div_le_iff₀ (by positivity : 0 < (2:Real)^k)).mpr hmul

private theorem exponentialTailNegligibleAgainstMonotoneRegularVariationV1
    (R L : Real → Real) (rho D b : Real) (hD : 0 ≤ D) (hb : 0 < b)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x)
    (hL : ∀ x : Real, 0 < x → 0 ≤ L x ∧ L x ≤ D * Real.exp (-b*x)) :
    ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)) := by
  intro s hs hsl
  obtain ⟨k,C,hC,hCev⟩ := monotoneRegularVariationPolynomialLowerBoundV1 R rho hR hMon
  let q := b * (1-s)
  have hq : 0 < q := mul_pos hb (sub_pos.mpr hsl)
  have hscale : Tendsto (fun x : Real => q*x) atTop atTop := by
    simpa using tendsto_id.const_mul_atTop hq
  have hExp := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hscale).const_mul (D/(C*q^k))
  rw [mul_zero] at hExp
  have hUpperLim : Tendsto (fun x : Real => (D/C) * (x^k * Real.exp (-q*x))) atTop (nhds 0) := by
    apply hExp.congr
    intro x
    change (D/(C*q^k)) * ((q*x)^k * Real.exp (-(q*x))) =
      (D/C) * (x^k * Real.exp (-q*x))
    have hPow : (q*x)^k = q^k*x^k := mul_pow _ _ _
    rw [hPow]
    have hCancel (a p e : ℝ) (hp : p ≠ 0) :
        D / (C*p) * (p*a*e) = (D/C) * (a*e) := by
      field_simp [ne_of_gt hC,hp]
      <;> ring
    simpa only [neg_mul] using hCancel (x^k) (q^k) (Real.exp (-(q*x)))
      (pow_ne_zero _ (ne_of_gt hq))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperLim
  · filter_upwards [eventually_gt_atTop (0:Real)] with x hx
    exact div_nonneg (hL _ (mul_pos (sub_pos.mpr hsl) hx)).1 (hR.1 x hx).le
  · filter_upwards [hCev,eventually_gt_atTop (0:Real)] with x hCx hx
    have hLx := hL _ (mul_pos (sub_pos.mpr hsl) hx)
    have hRpos := hR.1 x hx
    have hRec : 1 / R x ≤ x^k / C := by
      apply (le_div_iff₀ hC).mpr
      rw [div_mul_eq_mul_div,one_mul]
      exact (div_le_iff₀ hRpos).mpr (by simpa [mul_comm] using hCx)
    calc
      L ((1-s)*x) / R x ≤ (D * Real.exp (-b*((1-s)*x))) / R x :=
        div_le_div_of_nonneg_right hLx.2 hRpos.le
      _ = (D * Real.exp (-q*x)) * (1 / R x) := by
        congr 3 <;> simp only [q,div_eq_mul_inv,one_mul] <;> ring
      _ ≤ (D * Real.exp (-q*x)) * (x^k / C) :=
        mul_le_mul_of_nonneg_left hRec (mul_nonneg hD (Real.exp_pos _).le)
      _ = (D/C) * (x^k * Real.exp (-q*x)) := by ring

private theorem regularlyVaryingTailSandwichWithNegligibleRemainderV1
    (R A L H : Real → Real) (rho : Real)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hA : Tendsto (fun x : Real => A x / R x) atTop (nhds (1 : Real)))
    (hL : ∀ s : Real, 0 < s → s < 1 →
      Tendsto (fun x : Real => L ((1-s)*x) / R x) atTop (nhds (0 : Real)))
    (hLo : ∀ᶠ x : Real in atTop, A x ≤ H x)
    (hHi : ∀ s : Real, 0 < s → s < 1 →
      ∀ᶠ x : Real in atTop, H x ≤ A (s*x) + L ((1-s)*x)) :
    Tendsto (fun x : Real => H x / R x) atTop (nhds (1 : Real)) := by
  obtain ⟨hRp,hRs⟩ := hR
  apply tendsto_order.2
  constructor
  · intro a ha
    have h := hA.eventually (Ioi_mem_nhds ha)
    filter_upwards [h,hLo,eventually_gt_atTop (0 : Real)] with x hx hlox hxpos
    exact (show a < A x / R x from hx).trans_le (div_le_div_of_nonneg_right hlox (hRp x hxpos).le)
  · intro b hb
    have hc : ContinuousAt (fun s : ℝ => s ^ rho) 1 := by
      apply Real.continuousAt_rpow_const
      norm_num
    have hNear : {s : Real | s ^ rho < b} ∈ nhds (1 : Real) := by
      have hc' : Tendsto (fun s : ℝ => s ^ rho) (nhds 1) (nhds ((1:ℝ)^rho)) := hc
      have he : (1:ℝ)^rho < b := by simpa using hb
      exact hc'.eventually (Iio_mem_nhds he)
    obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp hNear
    let delta := min (e/2) (1/2 : Real)
    have hdp : 0 < delta := lt_min (by linarith) (by norm_num)
    have hdhalf : delta ≤ 1/2 := min_le_right _ _
    let s := 1 - delta
    have hsp : 0 < s := by dsimp [s]; linarith
    have hsl : s < 1 := by dsimp [s]; linarith
    have hsb : s ^ rho < b := by
      apply hball
      change dist s 1 < e
      rw [Real.dist_eq]
      have hh : s - 1 = -delta := by dsimp [s]; ring
      rw [hh,abs_neg,abs_of_pos hdp]
      exact (min_le_left _ _).trans_lt (by linarith)
    have hs : Tendsto (fun x : Real => s * x) atTop atTop := by
      simpa using tendsto_id.const_mul_atTop hsp
    have ha := (hA.comp hs).mul (hRs s hsp)
    rw [one_mul] at ha
    have hscaled : Tendsto (fun x => A (s*x) / R x) atTop (nhds (s ^ rho)) := by
      apply ha.congr'
      filter_upwards [eventually_gt_atTop (0 : Real)] with x hx
      change (A (s*x) / R (s*x)) * (R (s*x) / R x) = A (s*x) / R x
      field_simp [ne_of_gt (hRp _ (mul_pos hsp hx)),ne_of_gt (hRp x hx)]
    have hsum := hscaled.add (hL s hsp hsl)
    rw [add_zero] at hsum
    have hE := hsum.eventually_lt_const hsb
    filter_upwards [hE,hHi s hsp hsl,eventually_gt_atTop (0 : Real)] with x hEx hx hxp
    calc
      H x / R x ≤ (A (s*x) + L ((1-s)*x)) / R x :=
        div_le_div_of_nonneg_right hx (hRp x hxp).le
      _ = A (s*x) / R x + L ((1-s)*x) / R x := add_div _ _ _
      _ < b := hEx

open MeasureTheory Kyprianou.Ch07
open scoped ENNReal
theorem solution
    {W : Type} [MeasurableSpace W] (P : Measure W) [IsProbabilityMeasure P]
    (X Y : W → Real) (R : Real → Real) (rho D b : Real) (hD : 0 ≤ D) (hb : 0 < b)
    (hY : ∀ᵐ w ∂ P, 0 ≤ Y w)
    (hR : Kyprianou.Ch05.RegularlyVaryingAtInfinity R rho)
    (hRMon : ∀ x y : Real, 0 < x → x ≤ y → R y ≤ R x)
    (hA : Tendsto (fun x : Real => (P {w | x < X w}).toReal / R x) atTop (nhds (1 : Real)))
    (hB : ∀ x : Real, 0 < x → (P {w | x < Y w}).toReal ≤ D * Real.exp (-b*x)) :
    (Tendsto (fun x : Real => (P {w | x < X w + Y w}).toReal / R x) atTop (nhds (1 : Real))) ∧
      Kyprianou.Ch05.RegularlyVaryingAtInfinity (fun x : Real => (P {w | x < X w + Y w}).toReal) rho := by
  let A (x : Real) := (P {w | x < X w}).toReal
  let B (x : Real) := (P {w | x < Y w}).toReal
  let H (x : Real) := (P {w | x < X w + Y w}).toReal
  have hLo (x : Real) : A x ≤ H x := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hY] with w hw
    intro h
    change x < X w at h
    change x < X w + Y w
    linarith
  have hHi (s x : Real) : H x ≤ A (s*x) + B ((1-s)*x) := by
    let U : Set W := {w | s*x < X w}
    let V : Set W := {w | (1-s)*x < Y w}
    have hSub : {w | x < X w + Y w} ⊆ U ∪ V := by
      intro w hw
      by_contra! h
      have hX : X w ≤ s*x := le_of_not_gt (fun hlt => h (Or.inl hlt))
      have hY' : Y w ≤ (1-s)*x := le_of_not_gt (fun hlt => h (Or.inr hlt))
      change x < X w + Y w at hw
      nlinarith
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P U,measure_ne_top P V⟩)
      ((measure_mono hSub).trans (measure_union_le U V))
    rw [ENNReal.toReal_add (measure_ne_top P U) (measure_ne_top P V)] at hh
    exact hh
  have hNeg := exponentialTailNegligibleAgainstMonotoneRegularVariationV1 R B rho D b hD hb
    hR hRMon (fun x hx => ⟨ENNReal.toReal_nonneg,hB x hx⟩)
  have hr := regularlyVaryingTailSandwichWithNegligibleRemainderV1 R A B H rho
    hR hA hNeg (Eventually.of_forall hLo) (fun s _ _ => Eventually.of_forall (hHi s))
  have hH (x : Real) (hx : 0 < x) : 0 < H x := by
    have he : ∀ᶠ y : Real in atTop, (0 : Real) < A y / R y := hA.eventually (Ioi_mem_nhds zero_lt_one)
    obtain ⟨T,hT⟩ := eventually_atTop.mp he
    let y := max T x
    have hy : x ≤ y := le_max_right _ _
    have hp : 0 < A y := (div_pos_iff.mp (hT y (le_max_left _ _))).resolve_right
      (fun h => (not_lt_of_ge (hR.1 y (hx.trans_le hy)).le) h.2) |>.1
    have hh : H y ≤ H x :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (fun w hw => lt_of_le_of_lt hy hw))
    exact hp.trans_le ((hLo y).trans hh)
  exact ⟨hr,regularlyVaryingAtInfinity_of_tendsto_ratio_one hH hR.1 hr hR⟩
