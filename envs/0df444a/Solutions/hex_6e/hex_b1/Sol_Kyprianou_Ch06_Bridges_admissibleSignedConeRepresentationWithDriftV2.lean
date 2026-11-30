-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleSignedConeRepresentationWithDriftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:40:43.55889+00:00
-- url     : https://prove2.me/submissions/1b86733a-1372-4eee-846d-ccd018519163

import Theorems.hex_bd.hex_6b.Thm_Kyprianou_Ch06_Bridges_admissibleConeCompactifiedExponentMeasureV2
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
private abbrev U := Set.Icc (0 : Real) 1

private theorem coneKernels (a : Complex) (ha : 0 < a.re) :
    ∃ P G : C(U,Complex),
      (∀ x, P x = (↑(x : Real) : Complex)^a) ∧
      (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) ∧
      G ⟨1,by norm_num⟩ = -a ∧
      (∀ (x : U) (t : Real), 0 ≤ t → (x : Real) = Real.exp (-t) →
        P x = Complex.exp (-a*(t : Complex))) := by
  classical
  let p : Real → Complex := fun x => (x : Complex)^a
  have hp (x : Real) (hx : 0 < x) : ContinuousAt p x := by
    have hlog := (Complex.hasDerivAt_log (z := (x : Complex))
      (Complex.ofReal_mem_slitPlane.mpr hx)).continuousAt
    have h1 : ContinuousAt (fun y : Complex => Complex.log y * a) (x : Complex) :=
      hlog.mul continuousAt_const
    have h2 : ContinuousAt (fun y : Real => Complex.log (y : Complex)*a) x :=
      h1.comp Complex.continuous_ofReal.continuousAt
    have h : ContinuousAt (fun y : Real => Complex.exp (Complex.log (y : Complex)*a)) x :=
      Complex.continuous_exp.continuousAt.comp h2
    have he : (fun y : Real => Complex.exp (Complex.log (y : Complex)*a)) =ᶠ[𝓝 x] p := by
      filter_upwards [eventually_ne_nhds (ne_of_gt hx)] with y hy
      exact (Complex.cpow_def_of_ne_zero (by exact_mod_cast hy) a).symm
    exact h.congr_of_eventuallyEq he.symm
  have hp0 : ContinuousAt p 0 := by
    have h := Complex.continuousAt_cpow_zero_of_re_pos ha
    have hf : ContinuousAt (fun x : Real => ((x : Complex),a)) 0 :=
      Complex.continuous_ofReal.continuousAt.prodMk continuousAt_const
    have hh := h.comp (f := fun x : Real => ((x : Complex),a)) (x := (0:Real)) (by simpa using hf)
    exact hh
  have hpc : ContinuousOn p (Set.Icc (0 : Real) 1) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with he | hpos
    · subst x
      exact hp0.continuousWithinAt
    · exact (hp x hpos).continuousWithinAt
  let g : Real → Complex := Function.update (fun x => (p x-1)/(↑(1-x) : Complex)) 1 (-a)
  have hpone : p 1 = 1 := by simp [p]
  have hder : HasDerivAt p a 1 := by
    have h := (((Complex.hasDerivAt_log (z := 1) (by simp)).mul_const a).cexp).comp_ofReal
    have hh : HasDerivAt (fun x : Real => Complex.exp (Complex.log (x : Complex)*a)) a 1 := by simpa using h
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (show (1:Real) ≠ 0 by norm_num)] with x hx
    exact Complex.cpow_def_of_ne_zero (x := (x : Complex)) (by exact_mod_cast hx) a
  have hg1 : ContinuousAt g 1 := by
    apply continuousAt_update_same.mpr
    have hh := hder.tendsto_slope.neg
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x ≠ 1 := hx
    have hd : (↑(1-x) : Complex) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm hne)
    have hd' : (↑(x-1) : Complex) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    simp only [slope,hpone,vsub_eq_sub,Complex.real_smul,div_eq_mul_inv]
    push_cast at hd hd' ⊢
    field_simp
    ring
  have hgc : ContinuousOn g (Set.Icc (0 : Real) 1) := by
    intro x hx
    by_cases he : x = 1
    · subst x
      exact hg1.continuousWithinAt
    · apply (continuousWithinAt_update_of_ne he).mpr
      have hh : ContinuousWithinAt (fun x : Real => (↑(1-x) : Complex)) (Icc 0 1) x :=
        (show Continuous (fun x : Real => (↑(1-x) : Complex)) by fun_prop).continuousWithinAt
      exact ((hpc x hx).sub continuousWithinAt_const).div hh (by exact_mod_cast sub_ne_zero.mpr (Ne.symm he))
  let P : C(U,Complex) := ⟨fun x => p x, continuousOn_iff_continuous_restrict.mp hpc⟩
  let G : C(U,Complex) := ⟨fun x => g x, continuousOn_iff_continuous_restrict.mp hgc⟩
  refine ⟨P,G,fun _ => rfl,?_,?_,?_⟩
  · intro x
    change p x-1 = (↑(1-(x : Real)) : Complex)*g x
    by_cases he : (x : Real) = 1
    · simp [he,hpone,g]
    · rw [show g x = (p x-1)/(↑(1-(x : Real)) : Complex) from Function.update_of_ne he _ _]
      have hn : (↑(1-(x : Real)) : Complex) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr (Ne.symm he)
      field_simp
  · change g 1 = _
    simp [g]
  · intro x t ht he
    change (↑(x : Real) : Complex)^a = _
    rw [he,Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.exp_ne_zero (-t)),← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]
    push_cast
    congr 1
    ring

private abbrev K := U × U × U
private noncomputable def D (q : K) : Real := 2-(q.1 : Real)-(q.2.1 : Real)
private theorem Dnonneg (q : K) : 0 ≤ D q := by
  have hv := q.1.2.2
  have hw := q.2.1.2.2
  dsimp [D]; linarith
private theorem Dle (q : K) : D q ≤ 2 := by
  have hv := q.1.2.1
  have hw := q.2.1.2.1
  dsimp [D]; linarith
private def boundary : Set K := {q | (q.1 : Real) = 0 ∨ (q.2.1 : Real) = 0}
private def corner : Set K := {q | (q.1 : Real) = 1 ∧ (q.2.1 : Real) = 1}
private def coneInterior : Set K := boundaryᶜ ∩ cornerᶜ
private theorem boundary_measurable : MeasurableSet boundary := by
  unfold boundary
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).union
    (measurableSet_eq_fun (by fun_prop) measurable_const)
private theorem corner_measurable : MeasurableSet corner := by
  unfold corner
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)
private theorem interior_measurable : MeasurableSet coneInterior :=
  boundary_measurable.compl.inter corner_measurable.compl
private theorem Dpos (q : K) (hq : q ∈ coneInterior) : 0 < D q := by
  have hn : q ∉ corner := hq.2
  have hv := q.1.2.2
  have hw := q.2.1.2.2
  by_contra! hc
  have he : D q = 0 := le_antisymm hc (Dnonneg q)
  apply hn
  change (q.1 : Real) = 1 ∧ (q.2.1 : Real) = 1
  dsimp [D] at he
  constructor <;> linarith
private theorem graph_factor (q : K)
    (hg : (q.2.2 : Real)*D q = 1-(q.1 : Real))
    (P Q G H : C(U,Complex))
    (hP : ∀ x, P x-1 = (↑(1-(x : Real)) : Complex)*G x)
    (hQ : ∀ x, Q x-1 = (↑(1-(x : Real)) : Complex)*H x) :
    (↑(D q) : Complex)*((↑(q.2.2 : Real) : Complex)*G q.1 +
      (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1) = P q.1*Q q.2.1-1 := by
  have hg' : (1-(q.2.2 : Real))*D q = 1-(q.2.1 : Real) := by
    dsimp [D] at hg ⊢
    nlinarith only [hg]
  have ht := congrArg Complex.ofReal hg
  have hx := congrArg Complex.ofReal hg'
  push_cast at ht hx
  calc
    _ = (↑(1-(q.1 : Real)) : Complex)*G q.1 +
          P q.1*((↑(1-(q.2.1 : Real)) : Complex)*H q.2.1) := by
        push_cast
        linear_combination G q.1*ht + P q.1*H q.2.1*hx
    _ = _ := by rw [← hP,← hQ]; ring
private theorem realPowerKernelSign (s : Real) (hs : 0 < s)
    (P G : C(U,Complex))
    (hP : ∀ x, P x = (↑(x : Real) : Complex)^(s : Complex))
    (hG : ∀ x, P x-1 = (↑(1-(x : Real)) : Complex)*G x)
    (hG1 : G ⟨1,by norm_num⟩ = -(s : Complex)) (x : U) :
    0 ≤ (P x).re ∧ (P x).im = 0 ∧ (G x).re ≤ 0 := by
  have he : P x = (↑((x : Real)^s) : Complex) := by
    rw [hP,Complex.ofReal_cpow x.2.1]
  refine ⟨by rw [he,Complex.ofReal_re]; exact Real.rpow_nonneg x.2.1 _,
    by simp [he],?_⟩
  by_cases hx : (x : Real) = 1
  · have hx' : x = ⟨1,by norm_num⟩ := Subtype.ext hx
    rw [hx',hG1]
    simpa using hs.le
  · have hp : 0 < 1-(x : Real) := sub_pos.mpr (lt_of_le_of_ne x.2.2 hx)
    have hr := congrArg Complex.re (hG x)
    rw [he] at hr
    simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.mul_re,
      Complex.ofReal_im,zero_mul,sub_zero] at hr
    have hl := Real.rpow_le_one x.2.1 x.2.2 hs.le
    by_contra! hn
    nlinarith [mul_pos hp hn]
private theorem halfNegBound (s : Real) (hs : 0 < s) (lam : FiniteMeasure K)
    (hgraph : ∀ᵐ q ∂(lam : Measure K), (q.2.2 : Real)*D q = 1-(q.1 : Real))
    (P G : C(U,Complex))
    (hP : ∀ x, P x = (↑(x : Real) : Complex)^(s : Complex))
    (hG : ∀ x, P x-1 = (↑(1-(x : Real)) : Complex)*G x)
    (hG1 : G ⟨1,by norm_num⟩ = -(s : Complex)) :
    (∫ q, (↑(q.2.2 : Real) : Complex)*G q.1 +
      (↑(1-(q.2.2 : Real)) : Complex)*P q.1*G q.2.1 ∂(lam : Measure K)).re ≤
      -((lam : Measure K).real boundary)/2 := by
  let F : C(K,Complex) := ⟨fun q => (↑(q.2.2 : Real) : Complex)*G q.1 +
    (↑(1-(q.2.2 : Real)) : Complex)*P q.1*G q.2.1,by fun_prop⟩
  have hi := (BoundedContinuousFunction.mkOfCompact F).integrable (lam : Measure K)
  have hnonpos (q : K) : (F q).re ≤ 0 := by
    obtain ⟨hp0,hpi,hg1⟩ := realPowerKernelSign s hs P G hP hG hG1 q.1
    obtain ⟨_,_,hg2⟩ := realPowerKernelSign s hs P G hP hG hG1 q.2.1
    have hdir := q.2.2.2.1
    have hdir' := sub_nonneg.mpr q.2.2.2.2
    change ((↑(q.2.2 : Real) : Complex)*G q.1 +
      (↑(1-(q.2.2 : Real)) : Complex)*P q.1*G q.2.1).re ≤ 0
    simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,add_zero,hpi,mul_zero]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hdir hg1)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hdir' hp0) hg2)
  have hbd : ∀ᵐ q ∂(lam : Measure K), (F q).re ≤ boundary.indicator (fun _ => (-1/2 : Real)) q := by
    filter_upwards [hgraph] with q hg
    by_cases hq : q ∈ boundary
    · rw [Set.indicator_of_mem hq]
      have hfac := graph_factor q hg P P G G hG hG
      have hz (x : U) (hx : (x : Real) = 0) : P x = 0 := by
        rw [hP,hx,Complex.ofReal_zero,Complex.zero_cpow]
        exact_mod_cast hs.ne'
      have hprod : P q.1 * P q.2.1 = 0 := by
        rcases hq with hv | hw
        · rw [hz _ hv,zero_mul]
        · rw [hz _ hw,mul_zero]
      rw [hprod,zero_sub] at hfac
      change (↑(D q) : Complex)*F q = -1 at hfac
      have hre := congrArg Complex.re hfac
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        Complex.neg_re,Complex.one_re] at hre
      have hD := Dle q
      have hnon := hnonpos q
      have hh := mul_le_mul_of_nonpos_right hD hnon
      linarith
    · rw [Set.indicator_of_notMem hq]
      exact hnonpos q
  have hI := integral_mono_ae hi.re ((integrable_const (-1/2 : Real)).indicator boundary_measurable) hbd
  rw [integral_indicator boundary_measurable,setIntegral_const,smul_eq_mul] at hI
  change (∫ q, F q ∂(lam : Measure K)).re ≤ _
  have hh : ∫ q, (F q).re ∂(lam : Measure K) = (∫ q, F q ∂(lam : Measure K)).re := integral_re hi
  change (∫ q, (F q).re ∂(lam : Measure K)) ≤ _ at hI
  rw [hh] at hI
  linarith
private theorem truncBound (r : Real) (hr : 0 ≤ r) :
    min 1 r ≤ 2*(1-Real.exp (-r)) := by
  have he : (1+r)*Real.exp (-r) ≤ 1 := by
    calc
      _ ≤ Real.exp r * Real.exp (-r) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-r)
  have hh : 0 ≤ 1-Real.exp (-r) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  by_cases h : r ≤ 1
  · rw [min_eq_right h]
    have hh' := mul_le_mul_of_nonneg_right (show 1+r ≤ 2 by linarith) hh
    nlinarith
  · rw [min_eq_left (le_of_lt (not_le.mp h))]
    have hh' := mul_le_mul_of_nonneg_right (show 2 ≤ 1+r by linarith) hp.le
    nlinarith
private noncomputable def invCone (positive : Bool) (q : K) : NNReal × Real :=
  ((-Real.log (q.1 : Real)).toNNReal,
    if positive then -Real.log (q.2.1 : Real) else Real.log (q.2.1 : Real))
private theorem invCone_measurable (positive : Bool) : Measurable (invCone positive) := by
  cases positive <;> unfold invCone <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
private theorem invCone_values (positive : Bool) (q : K) :
    ((invCone positive q).1 : Real) = -Real.log (q.1 : Real) ∧
    |(invCone positive q).2| = -Real.log (q.2.1 : Real) := by
  have hv := Real.log_nonpos q.1.2.1 q.1.2.2
  have hw := Real.log_nonpos q.2.1.2.1 q.2.1.2.2
  constructor
  · exact Real.coe_toNNReal _ (neg_nonneg.mpr hv)
  · cases positive <;> simp [invCone,abs_of_nonpos hw,abs_of_nonneg (neg_nonneg.mpr hw)]
private theorem invCone_exp (positive : Bool) (q : K) (hq : q ∈ coneInterior) :
    Real.exp (-((invCone positive q).1 : Real)) = (q.1 : Real) ∧
    Real.exp (-|(invCone positive q).2|) = (q.2.1 : Real) := by
  have hbd : q ∉ boundary := hq.1
  have hv : 0 < (q.1 : Real) := lt_of_le_of_ne q.1.2.1 (by
    intro he; exact hbd (Or.inl he.symm))
  have hw : 0 < (q.2.1 : Real) := lt_of_le_of_ne q.2.1.2.1 (by
    intro he; exact hbd (Or.inr he.symm))
  obtain ⟨ht,hx⟩ := invCone_values positive q
  rw [ht,hx,neg_neg,neg_neg,Real.exp_log hv,Real.exp_log hw]
  exact ⟨rfl,rfl⟩
private theorem expKernelBound (a b : Complex) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re)
    (C : Real) (hC : 1 ≤ C) (hCa : ‖a‖ ≤ C) (hCb : ‖b‖ ≤ C) (z : NNReal × Real) :
    ‖Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex))-1‖ ≤
      (2*C)*min 1 ((z.1 : Real)+|z.2|) := by
  let w := -a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)
  let r := (z.1 : Real)+|z.2|
  have hw : ‖w‖ ≤ C*r := by
    dsimp [w,r]
    calc
      _ ≤ ‖-a*(↑(z.1 : Real) : Complex)‖ + ‖b*(↑(|z.2| : Real) : Complex)‖ := norm_sub_le _ _
      _ = ‖a‖*(z.1 : Real)+‖b‖*|z.2| := by simp [norm_mul,Complex.norm_of_nonneg z.1.2,Complex.norm_of_nonneg (abs_nonneg _)]
      _ ≤ C*(z.1 : Real)+C*|z.2| := add_le_add
        (mul_le_mul_of_nonneg_right hCa z.1.2) (mul_le_mul_of_nonneg_right hCb (abs_nonneg _))
      _ = _ := by ring
  have hre : w.re ≤ 0 := by
    dsimp [w]
    simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) z.1.2) (mul_nonneg hb (abs_nonneg _)))
  have htwo : ‖Complex.exp w-1‖ ≤ 2 := by
    calc
      _ ≤ ‖Complex.exp w‖+‖(1:Complex)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [Complex.norm_exp,norm_one]; linarith [Real.exp_le_one_iff.mpr hre]
  have hlin : ‖Complex.exp w-1‖ ≤ 2*‖w‖ := by
    by_cases hh : ‖w‖ ≤ 1
    · exact Complex.norm_exp_sub_one_le hh
    · linarith
  change ‖Complex.exp w-1‖ ≤ (2*C)*min 1 r
  by_cases hh : r ≤ 1
  · rw [min_eq_right hh]; linarith
  · rw [min_eq_left (le_of_lt (not_le.mp hh)),mul_one]; linarith

theorem solution (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ (d b : Real) (J : Measure (NNReal × Real)),
      0 ≤ d ∧ 0 ≤ b ∧ J {(0,0)} = 0 ∧
      J {z | if positive then z.2 < 0 else 0 < z.2} = 0 ∧
      Integrable (fun z => min 1 ((z.1 : Real) + |z.2|)) J ∧
      (∀ v t : Real, Integrable (fun z => Complex.exp (Complex.I *
        (↑(v*(z.1 : Real)+t*z.2) : Complex))-1) J) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*(z.1 : Real)) ∂mu) ≤ Real.exp (-s*d)) ∧
      (∀ s : Real, 0 ≤ s →
        (∫ z, Real.exp (-s*|z.2|) ∂mu) ≤ Real.exp (-s*b)) ∧
      (∀ v t : Real,
        (∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
          Complex.exp (Complex.I * (↑(v*d+t*(if positive then b else -b)) : Complex) +
            ∫ z, Complex.exp (Complex.I *
              (↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J)) := by
  classical
  letI : IsProbabilityMeasure mu := h.1
  obtain ⟨lam,hgraph,htrans⟩ := Bridges.admissibleConeCompactifiedExponentMeasureV2 positive mu h
  let L : Measure K := lam
  have hgraph' : ∀ᵐ q ∂L, (q.2.2 : Real)*D q = 1-(q.1 : Real) := hgraph
  let s (n : Nat) : Real := (↑(n+1 : Nat) : Real)⁻¹
  have hs (n : Nat) : 0 < s n := by positivity
  have hslim : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := Real)).comp (tendsto_add_atTop_nat 1))
  have hsc : Tendsto (fun n => (↑(s n) : Complex)) atTop (𝓝 0) := by
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hslim
    simpa [Function.comp_def] using hh
  have hnorm (n : Nat) :
      ‖∫ z, Complex.exp (-(s n : Complex)*(↑(z.1 : Real) : Complex)-
          (s n : Complex)*(↑(|z.2| : Real) : Complex)) ∂mu‖ ≤ Real.exp (-(L.real boundary)/2) := by
    obtain ⟨P,G,hP,hG,hG1,hE⟩ := coneKernels (s n : Complex) (by simpa using hs n)
    have hT := htrans (s n : Complex) (s n : Complex) P P G G hG hG hE hE
    rw [hT,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    exact halfNegBound (s n) (hs n) lam hgraph' P G hP hG hG1
  have hlimit : Tendsto (fun n => ∫ z, Complex.exp (-(s n : Complex)*(↑(z.1 : Real) : Complex)-
          (s n : Complex)*(↑(|z.2| : Real) : Complex)) ∂mu) atTop (𝓝 1) := by
    have hh := tendsto_integral_of_dominated_convergence (μ := mu)
      (F := fun n z => Complex.exp (-(s n : Complex)*(↑(z.1 : Real) : Complex)-
          (s n : Complex)*(↑(|z.2| : Real) : Complex))) (f := fun _ => (1:Complex))
      (fun _ => (1:Real))
    have hlim := hh (fun n => (show Measurable (fun z : NNReal × Real =>
      Complex.exp (-(s n : Complex)*(↑(z.1 : Real) : Complex)-
        (s n : Complex)*(↑(|z.2| : Real) : Complex))) by fun_prop).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun z => by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
          Complex.ofReal_im,mul_zero,sub_zero]
        exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs n).le) z.1.2)
          (mul_nonneg (hs n).le (abs_nonneg _))))
      (Eventually.of_forall fun z => by
        have he := Complex.continuous_exp.continuousAt.tendsto.comp
          ((hsc.neg.mul_const (↑(z.1 : Real) : Complex)).sub (hsc.mul_const (↑(|z.2| : Real) : Complex)))
        simpa [Function.comp_def] using he)
    simpa using hlim
  have hble : 1 ≤ Real.exp (-(L.real boundary)/2) := by
    have hh := continuous_norm.continuousAt.tendsto.comp hlimit
    have hh' : Tendsto (fun n => ‖∫ z, Complex.exp (-(s n : Complex)*(↑(z.1 : Real) : Complex)-
          (s n : Complex)*(↑(|z.2| : Real) : Complex)) ∂mu‖) atTop (𝓝 1) := by
      simpa [Function.comp_def] using hh
    exact le_of_tendsto hh' (Eventually.of_forall hnorm)
  have hB0 : L boundary = 0 := by
    have hh : 0 ≤ -(L.real boundary)/2 := Real.one_le_exp_iff.mp hble
    have hz : L.real boundary = 0 := by
      have hn : 0 ≤ L.real boundary := ENNReal.toReal_nonneg
      linarith
    exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right (measure_ne_top _ _)
  have hBae : ∀ᵐ q ∂L, q ∉ boundary := ae_iff.mpr (by simpa using hB0)
  have hEeq : L.restrict coneInterior = L.restrict cornerᶜ := by
    apply Measure.restrict_congr_set
    filter_upwards [hBae] with q hq
    change (q ∈ boundaryᶜ ∩ cornerᶜ) = (q ∈ cornerᶜ)
    simp [hq]
  let wt (q : K) : ENNReal := ENNReal.ofReal ((D q)⁻¹)
  have hwt : Measurable wt := by unfold wt D; fun_prop
  let N := (L.restrict coneInterior).withDensity wt
  let J := N.map (invCone positive)
  have hNae : ∀ᵐ q ∂N, q ∈ coneInterior :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem interior_measurable)
  have hNe : ∀ᵐ q ∂L.restrict coneInterior, q ∈ coneInterior := ae_restrict_mem interior_measurable
  have hJ0 : J {(0,0)} = 0 := by
    dsimp [J]
    rw [Measure.map_apply (invCone_measurable positive) (measurableSet_singleton _)]
    have hae : ∀ᵐ q ∂N, invCone positive q ≠ (0,0) := by
      filter_upwards [hNae] with q hq
      intro hzz
      obtain ⟨ht,hx⟩ := invCone_exp positive q hq
      rw [hzz] at ht hx
      simp at ht hx
      exact hq.2 ⟨ht.symm,hx.symm⟩
    change N {q | invCone positive q = (0,0)} = 0
    simpa only [not_not] using ae_iff.mp hae
  have hJsign : J {z | if positive then z.2 < 0 else 0 < z.2} = 0 := by
    dsimp [J]
    have hS : MeasurableSet {z : NNReal × Real | if positive then z.2 < 0 else 0 < z.2} := by
      cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact measurableSet_lt (by fun_prop) (by fun_prop)
    rw [Measure.map_apply (invCone_measurable positive) hS]
    have hae : ∀ᵐ q ∂N, ¬ (if positive then (invCone positive q).2 < 0 else 0 < (invCone positive q).2) := by
      filter_upwards [] with q
      have hh := Real.log_nonpos q.2.1.2.1 q.2.1.2.2
      cases positive <;> simp [invCone,not_lt.mpr hh] <;> linarith
    change N {q | if positive then (invCone positive q).2 < 0 else 0 < (invCone positive q).2} = 0
    simpa only [not_not] using ae_iff.mp hae
  let m (z : NNReal × Real) : Real := min 1 ((z.1 : Real)+|z.2|)
  have hmi : Integrable m J := by
    have hm : Measurable m := by unfold m; fun_prop
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hmap := lintegral_map (μ := N) (f := fun z => ENNReal.ofReal ‖m z‖)
      (g := invCone positive) (ENNReal.measurable_ofReal.comp hm.norm) (invCone_measurable positive)
    rw [show J = N.map (invCone positive) from rfl,hmap]
    have hg : Measurable (fun q : K => ENNReal.ofReal ‖m (invCone positive q)‖) :=
      ENNReal.measurable_ofReal.comp (hm.norm.comp (invCone_measurable positive))
    have hdens := lintegral_withDensity_eq_lintegral_mul (L.restrict coneInterior) hwt hg
    rw [show N = (L.restrict coneInterior).withDensity wt from rfl,hdens]
    calc
      _ ≤ ∫⁻ _ : K, (2 : ENNReal) ∂L.restrict coneInterior := by
        apply lintegral_mono_ae
        filter_upwards [hNe] with q hq
        obtain ⟨hv,hw⟩ := invCone_exp positive q hq
        let r := ((invCone positive q).1 : Real)+|(invCone positive q).2|
        have hr : 0 ≤ r := add_nonneg (invCone positive q).1.2 (abs_nonneg _)
        have hd := Dpos q hq
        have htr : m (invCone positive q) ≤ 2*D q := by
          change min 1 r ≤ _
          have he : Real.exp (-r) = (q.1 : Real)*(q.2.1 : Real) := by
            dsimp [r]
            rw [neg_add,Real.exp_add,hv,hw]
          have hh := truncBound r hr
          rw [he] at hh
          have hp := mul_nonneg (sub_nonneg.mpr q.1.2.2) (sub_nonneg.mpr q.2.1.2.2)
          dsimp [D]; nlinarith
        have hm0 : 0 ≤ m (invCone positive q) := le_min zero_le_one hr
        change wt q * ENNReal.ofReal ‖m (invCone positive q)‖ ≤ 2
        rw [Real.norm_eq_abs,abs_of_nonneg hm0]
        unfold wt
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le)]
        have hh : (D q)⁻¹*m (invCone positive q) ≤ 2 := by
          calc
            _ ≤ (D q)⁻¹*(2*D q) := mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hd.le)
            _ = 2 := by field_simp
        exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by norm_num)
      _ < ∞ := by
        rw [lintegral_const,Measure.restrict_apply_univ]
        change 2 * (lam : Measure K) coneInterior < ∞
        exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)
  let f (a b : Complex) (z : NNReal × Real) : Complex :=
    Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex))-1
  have hfm (a b : Complex) : Measurable (f a b) := by unfold f; fun_prop
  have hfi (a b : Complex) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) : Integrable (f a b) J := by
    let C := 1+‖a‖+‖b‖
    have hC : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg a,norm_nonneg b]
    exact (hmi.const_mul (2*C)).mono' (hfm a b).aestronglyMeasurable
      (Eventually.of_forall (expKernelBound a b ha hb C hC
        (by dsimp [C]; linarith [norm_nonneg b]) (by dsimp [C]; linarith [norm_nonneg a])))
  let d : Real := ∫ q in corner, (q.2.2 : Real) ∂L
  let c : Real := ∫ q in corner, 1-(q.2.2 : Real) ∂L
  have hd : 0 ≤ d := integral_nonneg fun q => q.2.2.2.1
  have hc : 0 ≤ c := integral_nonneg fun q => sub_nonneg.mpr q.2.2.2.2
  have hpos (a b : Complex) (ha : 0 < a.re) (hb : 0 < b.re) :
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-b*(c : Complex)+∫ z, f a b z ∂J) := by
    obtain ⟨P,G,hP,hG,hG1,hPV⟩ := coneKernels a ha
    obtain ⟨Q,H,hQ,hH,hH1,hQW⟩ := coneKernels b hb
    let F : C(K,Complex) := ⟨fun q => (↑(q.2.2 : Real) : Complex)*G q.1 +
        (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1,by fun_prop⟩
    have hT := htrans a b P Q G H hG hH hPV hQW
    rw [hT]
    congr 1
    have hFi := (BoundedContinuousFunction.mkOfCompact F).integrable L
    have hsplit := integral_add_compl corner_measurable hFi
    rw [← hEeq] at hsplit
    change (∫ q in corner, F q ∂L) + (∫ q in coneInterior, F q ∂L) = (∫ q, F q ∂L) at hsplit
    change (∫ q, F q ∂L) = _
    rw [← hsplit]
    have hcorner : (∫ q in corner, F q ∂L) = -a*(d : Complex)-b*(c : Complex) := by
      have he : (∫ q in corner, F q ∂L) =
          ∫ q in corner, (-a)*(↑(q.2.2 : Real) : Complex)+(-b)*(↑(1-(q.2.2 : Real)) : Complex) ∂L := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := L) corner_measurable] with q hq
        have h1 : q.1 = ⟨1,by norm_num⟩ := Subtype.ext hq.1
        have h2 : q.2.1 = ⟨1,by norm_num⟩ := Subtype.ext hq.2
        change (↑(q.2.2 : Real) : Complex)*G q.1 +
          (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1 = _
        rw [h1,h2,hG1,hH1,hP]
        simp only [Complex.ofReal_one,Complex.one_cpow,mul_one]
        ring
      rw [he]
      let p : C(K,Complex) := ⟨fun q => (-a)*(↑(q.2.2 : Real) : Complex),by fun_prop⟩
      let qf : C(K,Complex) := ⟨fun q => (-b)*(↑(1-(q.2.2 : Real)) : Complex),by fun_prop⟩
      have hp := (BoundedContinuousFunction.mkOfCompact p).integrable (L.restrict corner)
      have hq := (BoundedContinuousFunction.mkOfCompact qf).integrable (L.restrict corner)
      change Integrable (fun q => p q) (L.restrict corner) at hp
      change Integrable (fun q => qf q) (L.restrict corner) at hq
      change (∫ q in corner, p q + qf q ∂L) = _
      rw [integral_add hp hq]
      dsimp [p,qf]
      rw [integral_const_mul,integral_const_mul]
      have hdC : (∫ q in corner, (↑(q.2.2 : Real) : Complex) ∂L) = (d : Complex) :=
        integral_ofReal (𝕜 := Complex) (μ := L.restrict corner) (f := fun q : K => (q.2.2 : Real))
      have hcC : (∫ q in corner, (↑(1-(q.2.2 : Real)) : Complex) ∂L) = (c : Complex) :=
        integral_ofReal (𝕜 := Complex) (μ := L.restrict corner) (f := fun q : K => 1-(q.2.2 : Real))
      calc
        _ = (-a)*(d : Complex)+(-b)*(c : Complex) :=
          congrArg₂ (fun x y : Complex => (-a)*x+(-b)*y) hdC hcC
        _ = _ := by ring
    have hInterior : (∫ q in coneInterior, F q ∂L) = ∫ z, f a b z ∂J := by
      rw [show J = N.map (invCone positive) from rfl,
        integral_map (invCone_measurable positive).aemeasurable (hfm a b).aestronglyMeasurable]
      have he := integral_withDensity_eq_integral_toReal_smul (μ := L.restrict coneInterior)
        (f := wt) hwt (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun q => f a b (invCone positive q))
      rw [show N = (L.restrict coneInterior).withDensity wt from rfl,he]
      apply integral_congr_ae
      filter_upwards [hNe,(ae_mono Measure.restrict_le_self hgraph')] with q hq hg
      have hD := Dpos q hq
      obtain ⟨hv,hw⟩ := invCone_exp positive q hq
      have hv' := hPV q.1 _ (invCone positive q).1.2 hv.symm
      have hw' := hQW q.2.1 _ (abs_nonneg _) hw.symm
      have hfac' : (↑(D q) : Complex)*F q = f a b (invCone positive q) := by
        calc
          _ = P q.1 * Q q.2.1 - 1 := graph_factor q hg P Q G H hG hH
          _ = _ := by
            rw [hv',hw',← Complex.exp_add]
            dsimp [f]
            congr 2
            ring
      rw [show (wt q).toReal = (D q)⁻¹ from ENNReal.toReal_ofReal (inv_nonneg.mpr hD.le),
        ← hfac',Complex.real_smul,Complex.ofReal_inv]
      have hDne : (↑(D q) : Complex) ≠ 0 := by exact_mod_cast hD.ne'
      field_simp
    rw [hcorner,hInterior]
  -- Extend the formula to the closed right half-planes by dominated convergence.
  have hclosed (a b : Complex) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) :
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
        Complex.exp (-a*(d : Complex)-b*(c : Complex)+∫ z, f a b z ∂J) := by
    let A (n : Nat) := a+(s n : Complex)
    let B (n : Nat) := b+(s n : Complex)
    have hA (n : Nat) : 0 < (A n).re := by change 0 < a.re + s n; linarith [hs n]
    have hB (n : Nat) : 0 < (B n).re := by change 0 < b.re + s n; linarith [hs n]
    have hAlim : Tendsto A atTop (𝓝 a) := by simpa [A] using hsc.const_add a
    have hBlim : Tendsto B atTop (𝓝 b) := by simpa [B] using hsc.const_add b
    have hpoint (z : NNReal × Real) :
        Tendsto (fun n => Complex.exp (-A n*(↑(z.1 : Real) : Complex)-B n*(↑(|z.2| : Real) : Complex))) atTop
          (𝓝 (Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        ((hAlim.neg.mul_const _).sub (hBlim.mul_const _))
    have hmu := tendsto_integral_of_dominated_convergence (μ := mu)
      (F := fun n z => Complex.exp (-A n*(↑(z.1 : Real) : Complex)-B n*(↑(|z.2| : Real) : Complex)))
      (f := fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)))
      (fun _ => (1:Real))
      (fun n => (show Measurable (fun z : NNReal × Real =>
        Complex.exp (-A n*(↑(z.1 : Real) : Complex)-B n*(↑(|z.2| : Real) : Complex))) by fun_prop).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun z => by
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
          Complex.ofReal_im,mul_zero,sub_zero]
        exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hA n).le) z.1.2)
          (mul_nonneg (hB n).le (abs_nonneg _))))
      (Eventually.of_forall hpoint)
    let C := 2+‖a‖+‖b‖
    have hC : 1 ≤ C := by dsimp [C]; linarith [norm_nonneg a,norm_nonneg b]
    have hsle (n : Nat) : s n ≤ 1 := by
      dsimp [s]
      apply inv_le_one_of_one_le₀
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hCa (n : Nat) : ‖A n‖ ≤ C := by
      dsimp [A,C]
      have hh := norm_add_le a (s n : Complex)
      rw [Complex.norm_of_nonneg (hs n).le] at hh
      linarith [hsle n,norm_nonneg b]
    have hCb (n : Nat) : ‖B n‖ ≤ C := by
      dsimp [B,C]
      have hh := norm_add_le b (s n : Complex)
      rw [Complex.norm_of_nonneg (hs n).le] at hh
      linarith [hsle n,norm_nonneg a]
    have hJlim := tendsto_integral_of_dominated_convergence (μ := J)
      (F := fun n => f (A n) (B n)) (f := f a b) (fun z => (2*C)*m z)
      (fun n => (hfm _ _).aestronglyMeasurable) (hmi.const_mul _)
      (fun n => Eventually.of_forall (expKernelBound _ _ (hA n).le (hB n).le C hC (hCa n) (hCb n)))
      (Eventually.of_forall fun z => (hpoint z).sub_const 1)
    have hrhs := Complex.continuous_exp.continuousAt.tendsto.comp
      (((hAlim.neg.mul_const (d : Complex)).sub (hBlim.mul_const (c : Complex))).add hJlim)
    have he (n : Nat) := hpos (A n) (B n) (hA n) (hB n)
    exact tendsto_nhds_unique hmu (hrhs.congr' (Eventually.of_forall fun n => (he n).symm))
  have hsign : ∀ᵐ z ∂mu, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    apply ae_iff.mpr
    have hs : MeasurableSet {z : NNReal × Real | if positive then 0 ≤ z.2 else z.2 ≤ 0} := by
      cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact measurableSet_le (by fun_prop) (by fun_prop)
    rw [show {z : NNReal × Real | ¬ (if positive then 0 ≤ z.2 else z.2 ≤ 0)} =
      {z | if positive then 0 ≤ z.2 else z.2 ≤ 0}ᶜ from rfl,
      measure_compl hs (measure_ne_top _ _),measure_univ,h.2.1,tsub_self]
  have hJae : ∀ᵐ z ∂J, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    apply ae_iff.mpr
    cases positive <;> simpa [not_le] using hJsign
  have hcharEq (v t : Real) (z : NNReal × Real)
      (hz : if positive then 0 ≤ z.2 else z.2 ≤ 0) :
      Complex.exp (-(-Complex.I*(v : Complex))*(↑(z.1 : Real) : Complex)-
        (-Complex.I*(↑(if positive then t else -t) : Complex))*(↑(|z.2| : Real) : Complex)) =
        Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) := by
    cases positive
    · simp only [Bool.false_eq_true,if_false] at hz ⊢
      rw [abs_of_nonpos hz]
      push_cast; congr 1; ring
    · simp only [if_true] at hz ⊢
      rw [abs_of_nonneg hz]
      push_cast; congr 1; ring
  have hLaplace (s : Real) (hs : 0 ≤ s) (time : Bool) :
      (∫ z, Real.exp (-s*(if time then (z.1 : Real) else |z.2|)) ∂mu) ≤
        Real.exp (-s*(if time then d else c)) := by
    let a : Complex := if time then s else 0
    let b : Complex := if time then 0 else s
    have ha : 0 ≤ a.re := by cases time <;> simp [a,hs]
    have hb : 0 ≤ b.re := by cases time <;> simp [b,hs]
    have he := hclosed a b ha hb
    have hmuEq : (↑(∫ z, Real.exp (-s*(if time then (z.1 : Real) else |z.2|)) ∂mu) : Complex) =
        ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu := by
      calc
        _ = ∫ z, (↑(Real.exp (-s*(if time then (z.1 : Real) else |z.2|))) : Complex) ∂mu :=
          (integral_ofReal (𝕜 := Complex)).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [] with z
          cases time <;> simp [a,b,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    rw [← hmuEq] at he
    have hnon : (∫ z, f a b z ∂J).re ≤ 0 := by
      have hI : Integrable (f a b) J := hfi a b ha hb
      have hre : ∫ z, (f a b z).re ∂J = (∫ z, f a b z ∂J).re := integral_re hI
      rw [← hre]
      apply integral_nonpos
      intro z
      change (Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex))-1).re ≤ 0
      rw [Complex.sub_re,Complex.one_re,Complex.exp_re]
      have hZ : (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)).re ≤ 0 := by
        simp only [Complex.sub_re,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
        exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) z.1.2) (mul_nonneg hb (abs_nonneg _)))
      let w : Complex := -a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)
      have hle := mul_le_mul_of_nonneg_left (Real.cos_le_one w.im) (Real.exp_pos w.re).le
      change Real.exp w.re * Real.cos w.im - 1 ≤ 0
      change w.re ≤ 0 at hZ
      rw [mul_one] at hle
      linarith [Real.exp_le_one_iff.mpr hZ]
    have hnorm := congrArg norm he
    have hnn : 0 ≤ ∫ z, Real.exp (-s*(if time then (z.1 : Real) else |z.2|)) ∂mu :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    rw [Complex.norm_of_nonneg hnn,Complex.norm_exp] at hnorm
    rw [hnorm]
    apply Real.exp_le_exp.mpr
    cases time <;> simp [a,b,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.neg_re] at hnon ⊢ <;> linarith
  refine ⟨d,c,J,hd,hc,hJ0,hJsign,hmi,?_,?_,?_,?_⟩
  · intro v t
    have hi := hfi (-Complex.I*(v : Complex)) (-Complex.I*(↑(if positive then t else -t) : Complex))
      (by simp [Complex.mul_re]) (by simp [Complex.mul_re])
    apply hi.congr
    filter_upwards [hJae] with z hz
    dsimp [f]
    rw [hcharEq v t z hz]
  · intro s hs
    simpa using hLaplace s hs true
  · intro s hs
    simpa using hLaplace s hs false
  · intro v t
    let a := -Complex.I*(v : Complex)
    let b := -Complex.I*(↑(if positive then t else -t) : Complex)
    have he := hclosed a b (by dsimp [a]; simp [Complex.mul_re]) (by dsimp [b]; simp [Complex.mul_re])
    have hmuEq : (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
        ∫ z, Complex.exp (Complex.I * (↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu := by
      apply integral_congr_ae
      filter_upwards [hsign] with z hz
      exact hcharEq v t z hz
    have hJEq : (∫ z, f a b z ∂J) =
        ∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex))-1 ∂J := by
      apply integral_congr_ae
      filter_upwards [hJae] with z hz
      dsimp [f,a,b]
      rw [hcharEq v t z hz]
    rw [hmuEq,hJEq] at he
    rw [he]
    congr 1
    dsimp [a,b]
    cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;> push_cast <;> ring
