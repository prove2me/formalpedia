-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.admissibleConeCompactifiedExponentMeasureV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:34:32.624135+00:00
-- url     : https://prove2.me/submissions/c57ef309-65af-469d-9609-47ca4c782fa3

import Theorems.hex_be.hex_a5.Thm_Kyprianou_Ch06_Bridges_admissibleSignedConeRootApproximationV2
import Theorems.hex_4b.hex_f0.Thm_Kyprianou_Ch06_Bridges_compactFiniteMeasureMassBoundedClusterV2
import Definitions.hex_55.hex_ae.Def_Kyprianou_Ch06_AdmissibleWienerHopfFactor
import Mathlib
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private abbrev U := Set.Icc (0 : Real) 1
private abbrev K := U × U × U
private noncomputable def ec (t : Real) : U :=
  ⟨Real.exp (-|t|), (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩
private noncomputable def V (z : NNReal × Real) : U := ec (z.1 : Real)
private noncomputable def W (z : NNReal × Real) : U := ec z.2
private noncomputable def delta (z : NNReal × Real) : Real := 2-(V z : Real)-(W z : Real)
private theorem delta_nonneg (z : NNReal × Real) : 0 ≤ delta z := by
  have hv := (V z).2.2
  have hw := (W z).2.2
  dsimp [delta]; linarith
private noncomputable def dir (z : NNReal × Real) : U :=
  ⟨(1-(V z : Real))/delta z, div_nonneg (sub_nonneg.mpr (V z).2.2) (delta_nonneg z), by
    by_cases hd : delta z = 0
    · simp [hd]
    · apply (div_le_one (lt_of_le_of_ne (delta_nonneg z) (Ne.symm hd))).mpr
      have hw := (W z).2.2
      dsimp [delta]; linarith⟩
private noncomputable def liftCone (z : NNReal × Real) : K := (V z,W z,dir z)
private theorem liftCone_measurable : Measurable liftCone := by
  have he : Measurable ec := by
    apply Measurable.subtype_mk
    exact Real.continuous_exp.measurable.comp (continuous_abs.measurable.neg)
  have hV : Measurable V := he.comp (by fun_prop)
  have hW : Measurable W := he.comp measurable_snd
  have hvc : Measurable (fun z => (V z : Real)) := measurable_subtype_coe.comp hV
  have hwc : Measurable (fun z => (W z : Real)) := measurable_subtype_coe.comp hW
  have hd : Measurable delta := (measurable_const.sub hvc).sub hwc
  have hh : Measurable dir :=
    ((measurable_const.sub hvc).div hd).subtype_mk
  exact hV.prodMk (hW.prodMk hh)
private theorem graph_lift (z : NNReal × Real) :
    ((dir z : Real) * delta z) = 1-(V z : Real) := by
  change (1-(V z : Real))/delta z * delta z = _
  by_cases hd : delta z = 0
  · have hv := (V z).2.2
    have hw := (W z).2.2
    have hd' : 2-(V z : Real)-(W z : Real) = 0 := hd
    rw [hd, mul_zero]
    linarith
  · field_simp
private theorem graph_lift_other (z : NNReal × Real) :
    (1-(dir z : Real)) * delta z = 1-(W z : Real) := by
  have h := graph_lift z
  dsimp [delta] at h ⊢
  nlinarith only [h]
private theorem compactIntegralComplex {A : Type} [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [CompactSpace A]
    (l : Filter Nat) (m : Nat → FiniteMeasure A) (m0 : FiniteMeasure A)
    (hm : Tendsto m l (𝓝 m0)) (f : C(A,Complex)) :
    Tendsto (fun n => ∫ q, f q ∂(m n : Measure A)) l
      (𝓝 (∫ q, f q ∂(m0 : Measure A))) := by
  let r : C(A,Real) := ⟨fun q => (f q).re, Complex.continuous_re.comp f.continuous⟩
  let i : C(A,Real) := ⟨fun q => (f q).im, Complex.continuous_im.comp f.continuous⟩
  have hr := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm)
    (BoundedContinuousFunction.mkOfCompact r)
  have hi := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hm)
    (BoundedContinuousFunction.mkOfCompact i)
  have he (v : FiniteMeasure A) :
      (∫ q, f q ∂(v : Measure A)) =
        (↑(∫ q, r q ∂(v : Measure A)) : Complex) +
          (↑(∫ q, i q ∂(v : Measure A)) : Complex)*Complex.I := by
    have hf := (BoundedContinuousFunction.mkOfCompact f).integrable (v : Measure A)
    have hrr : (∫ q, r q ∂(v : Measure A)) = (∫ q, f q ∂(v : Measure A)).re :=
      integral_re hf
    have hii : (∫ q, i q ∂(v : Measure A)) = (∫ q, f q ∂(v : Measure A)).im :=
      integral_im hf
    rw [hrr,hii,Complex.re_add_im]
  have hr' : Tendsto (fun n => (↑(∫ q, r q ∂(m n : Measure A)) : Complex)) l
      (𝓝 (↑(∫ q, r q ∂(m0 : Measure A)) : Complex)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hi' : Tendsto (fun n => (↑(∫ q, i q ∂(m n : Measure A)) : Complex)) l
      (𝓝 (↑(∫ q, i q ∂(m0 : Measure A)) : Complex)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hi
  rw [he m0]
  exact (hr'.add (hi'.mul_const Complex.I)).congr' (Eventually.of_forall fun n => (he (m n)).symm)

-- The Euler approximation for a variable complex exponent.
private theorem eulerLimit (l : Filter Nat) [l.NeBot] (z : Nat → Complex) (D : Complex)
    (hz : Tendsto z l (𝓝 1))
    (hD : Tendsto (fun n => (↑(n+1 : Nat) : Complex) * (z n - 1)) l (𝓝 D)) :
    Tendsto (fun n => z n ^ (n+1)) l (𝓝 (Complex.exp D)) := by
  classical
  let q : Complex → Complex := Function.update (fun w => Complex.log w / (w-1)) 1 1
  have hq : ContinuousAt q 1 := by
    apply continuousAt_update_same.mpr
    have hd : HasDerivAt Complex.log 1 1 := by
      simpa using (Complex.hasDerivAt_log (z := 1) (by simp))
    have hs := hd.tendsto_slope
    apply hs.congr'
    filter_upwards [] with w
    simp [slope, div_eq_mul_inv, mul_comm]
  have hqz : Tendsto (fun n => q (z n)) l (𝓝 1) := by
    have hh := hq.tendsto.comp hz
    change Tendsto (q ∘ z) l (𝓝 1)
    simpa only [q,Function.update_self] using hh
  have hprod := hD.mul hqz
  have hlog : Tendsto (fun n => (↑(n+1 : Nat) : Complex)*Complex.log (z n)) l (𝓝 D) := by
    rw [mul_one] at hprod
    apply hprod.congr'
    filter_upwards [] with n
    by_cases he : z n = 1
    · simp [he,q]
    · have hn : z n - 1 ≠ 0 := sub_ne_zero.mpr he
      dsimp [q]
      rw [Function.update_of_ne he]
      field_simp
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp hlog
  apply hexp.congr'
  have hne : ∀ᶠ n in l, z n ≠ 0 := hz.eventually_ne (by norm_num)
  filter_upwards [hne] with n hn
  change Complex.exp ((↑(n+1 : Nat) : Complex) * Complex.log (z n)) = _
  rw [Complex.exp_nat_mul,Complex.exp_log hn]

theorem solution (positive : Bool) (mu : Measure (NNReal × Real))
    (h : IsAdmissibleWienerHopfFactor positive mu) :
    ∃ lam : FiniteMeasure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1),
      (∀ᵐ q ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1)),
        (q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real)) = 1-(q.1 : Real)) ∧
      ∀ (a b : Complex) (P Q G H : C(Set.Icc (0 : Real) 1,Complex)),
        (∀ x, P x - 1 = (↑(1-(x : Real)) : Complex)*G x) →
        (∀ x, Q x - 1 = (↑(1-(x : Real)) : Complex)*H x) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → P x = Complex.exp (-a*(t : Complex))) →
        (∀ (x : Set.Icc (0 : Real) 1) (t : Real), 0 ≤ t →
          (x : Real) = Real.exp (-t) → Q x = Complex.exp (-b*(t : Complex))) →
        (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu) =
          Complex.exp (∫ q, (↑(q.2.2 : Real) : Complex)*G q.1 +
            (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1 ∂(lam : Measure (Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1 × Set.Icc (0 : Real) 1))) := by
  classical
  obtain ⟨nu,C,hC,hnu⟩ := Bridges.admissibleSignedConeRootApproximationV2 positive mu h
  letI : IsProbabilityMeasure mu := h.1
  have hprob (n : Nat) : IsProbabilityMeasure (nu n) := (hnu n).1
  let M (n : Nat) : Measure K :=
    (((↑(n+1 : Nat) : ENNReal) • (nu n).withDensity (fun z => ENNReal.ofReal (delta z))).map liftCone)
  have hdm : Measurable delta := by
    have hV : Measurable (fun z => (V z : Real)) := by
      change Measurable (fun z : NNReal × Real => Real.exp (-|(z.1 : Real)|))
      fun_prop
    have hW : Measurable (fun z => (W z : Real)) := by
      change Measurable (fun z : NNReal × Real => Real.exp (-|z.2|))
      fun_prop
    exact (measurable_const.sub hV).sub hW
  have hbound (n : Nat) : M n univ ≤ ENNReal.ofReal (2*C) := by
    letI : IsProbabilityMeasure (nu n) := hprob n
    have h1 : Integrable (fun z : NNReal × Real => Real.exp (-(z.1 : Real))) (nu n) := by
      apply Integrable.of_bound (C := 1)
      · exact (show Measurable (fun z : NNReal × Real => Real.exp (-(z.1 : Real))) by fun_prop).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr z.1.2)
    have h2 : Integrable (fun z : NNReal × Real => Real.exp (-|z.2|)) (nu n) := by
      apply Integrable.of_bound (C := 1)
      · exact (show Measurable (fun z : NNReal × Real => Real.exp (-|z.2|)) by fun_prop).aestronglyMeasurable
      · exact Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
    have hde : delta = fun z => 2 - Real.exp (-(z.1 : Real)) - Real.exp (-|z.2|) := by
      funext z
      simp [delta,V,W,ec,abs_of_nonneg z.1.2]
    have hdi : Integrable delta (nu n) := by rw [hde]; exact ((integrable_const _).sub h1).sub h2
    have hdint : (∫ z, delta z ∂nu n) =
        2-(∫ z, Real.exp (-(z.1 : Real)) ∂nu n)-(∫ z, Real.exp (-|z.2|) ∂nu n) := by
      rw [hde]
      let f : NNReal × Real → Real := fun _ => 2
      let g : NNReal × Real → Real := fun z => Real.exp (-(z.1 : Real))
      let k : NNReal × Real → Real := fun z => Real.exp (-|z.2|)
      have hf : Integrable f (nu n) := integrable_const _
      calc
        _ = (∫ z, f z - g z ∂nu n) - (∫ z, k z ∂nu n) :=
          integral_sub (hf.sub h1) h2
        _ = ((∫ z, f z ∂nu n) - (∫ z, g z ∂nu n)) - (∫ z, k z ∂nu n) := by
          rw [integral_sub hf h1]
        _ = _ := by simp [f,g,k]
    dsimp [M]
    rw [Measure.map_apply liftCone_measurable MeasurableSet.univ,Set.preimage_univ,Measure.smul_apply,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall delta_nonneg)]
    rw [smul_eq_mul]
    have hcast : (↑(n+1 : Nat) : ENNReal) = ENNReal.ofReal (↑(n+1 : Nat) : Real) := by exact (ENNReal.ofReal_natCast (n+1)).symm
    rw [hcast,← ENNReal.ofReal_mul (by positivity),hdint]
    apply ENNReal.ofReal_le_ofReal
    have ht := (hnu n).2.2.2.1
    have hx := (hnu n).2.2.2.2
    push_cast at ht hx ⊢
    nlinarith only [ht,hx]
  let m (n : Nat) : FiniteMeasure K := ⟨M n, ⟨lt_of_le_of_lt (hbound n) ENNReal.ofReal_lt_top⟩⟩
  let B : NNReal := ⟨2*C,by positivity⟩
  have hm (n : Nat) : (m n).mass ≤ B := by
    change (M n univ).toNNReal ≤ B
    have hh := ENNReal.toNNReal_mono (b := (B : ENNReal)) (by simp)
      (show M n univ ≤ (B : ENNReal) from by
        rw [ENNReal.coe_nnreal_eq]; exact hbound n)
    simpa using hh
  obtain ⟨lam,_,hcl⟩ := Bridges.compactFiniteMeasureMassBoundedClusterV2 m B hm
  let l := atTop ⊓ Filter.comap m (𝓝 lam)
  haveI : l.NeBot := by
    apply Filter.inf_neBot_iff.mpr
    intro s hs t ht
    obtain ⟨v,hv,hvt⟩ := Filter.mem_comap.mp ht
    have hf := (mapClusterPt_iff_frequently.mp hcl v hv).and_eventually hs
    obtain ⟨n,hn,hsn⟩ := hf.exists
    exact ⟨n,hsn,hvt hn⟩
  have hl : l ≤ atTop := inf_le_left
  have hlim : Tendsto m l (𝓝 lam) := Filter.map_le_iff_le_comap.mpr inf_le_right
  have hgraph : ∀ᵐ q ∂(lam : Measure K),
      (q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real)) = 1-(q.1 : Real) := by
    let f : C(K,Real) := ⟨fun q => ((q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real))-(1-(q.1 : Real)))^2,
      by fun_prop⟩
    have hf (n : Nat) : (∫ q, f q ∂(m n : Measure K)) = 0 := by
      change ∫ q, f q ∂M n = 0
      rw [show M n = Measure.map liftCone _ from rfl, integral_map liftCone_measurable.aemeasurable
        f.continuous.measurable.aestronglyMeasurable]
      have he (z : NNReal × Real) : f (liftCone z) = 0 := by
        change ((dir z : Real)*delta z-(1-(V z : Real)))^2=0
        rw [graph_lift,sub_self]; norm_num
      simp [he]
    have htest := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
      (BoundedContinuousFunction.mkOfCompact f)
    change Tendsto (fun n => ∫ q, f q ∂(m n : Measure K)) l (𝓝 (∫ q, f q ∂(lam : Measure K))) at htest
    have hzero := tendsto_nhds_unique htest (show Tendsto (fun n => ∫ q, f q ∂(m n : Measure K)) l (𝓝 0) by simpa [hf] using tendsto_const_nhds (x := (0:Real)))
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      ((BoundedContinuousFunction.mkOfCompact f).integrable (lam : Measure K))).mp hzero
    filter_upwards [hae] with q hq
    change ((q.2.2 : Real)*(2-(q.1 : Real)-(q.2.1 : Real))-(1-(q.1 : Real)))^2=0 at hq
    apply sub_eq_zero.mp
    nlinarith only [hq]
  refine ⟨lam,hgraph,?_⟩
  intro a b P Q G H hP hQ hPV hQW
  let F : C(K,Complex) := ⟨fun q => (↑(q.2.2 : Real) : Complex)*G q.1 +
      (↑(1-(q.2.2 : Real)) : Complex)*P q.1*H q.2.1, by fun_prop⟩
  let Z (n : Nat) : Complex := ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂nu n
  have hfact (z : NNReal × Real) :
      (↑(delta z) : Complex)*F (liftCone z) =
        Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex))-1 := by
    have hv : P (V z) = Complex.exp (-a*(↑(z.1 : Real) : Complex)) :=
      hPV _ _ z.1.2 (by simp [V,ec,abs_of_nonneg z.1.2])
    have hw : Q (W z) = Complex.exp (-b*(↑(|z.2| : Real) : Complex)) :=
      hQW _ _ (abs_nonneg _) rfl
    have ht := congrArg Complex.ofReal (graph_lift z)
    have hx := congrArg Complex.ofReal (graph_lift_other z)
    push_cast at ht hx
    change (↑(delta z) : Complex)*((↑(dir z : Real) : Complex)*G (V z) +
      (↑(1-(dir z : Real)) : Complex)*P (V z)*H (W z)) = _
    calc
      _ = (↑(1-(V z : Real)) : Complex)*G (V z) +
          P (V z)*((↑(1-(W z : Real)) : Complex)*H (W z)) := by
        push_cast
        linear_combination G (V z)*ht + P (V z)*H (W z)*hx
      _ = P (V z)*Q (W z)-1 := by rw [← hP,← hQ]; ring
      _ = _ := by rw [hv,hw,← Complex.exp_add]; congr 2; ring
  have hD (n : Nat) :
      (∫ q, F q ∂(m n : Measure K)) = (↑(n+1 : Nat) : Complex)*(Z n-1) := by
    letI : IsProbabilityMeasure (nu n) := hprob n
    have hF : Measurable F := F.continuous.measurable
    have hi : Integrable (fun z => Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex))) (nu n) := by
      have he : (fun z : NNReal × Real => Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex))) =
          fun z => P (V z)*Q (W z) := by
        funext z
        rw [hPV _ _ z.1.2 (by simp [V,ec,abs_of_nonneg z.1.2]),hQW _ _ (abs_nonneg _) rfl,← Complex.exp_add]
        congr 1 <;> ring <;> rfl
      rw [he]
      let f : C(K,Complex) := ⟨fun q => P q.1*Q q.2.1,by fun_prop⟩
      exact ((BoundedContinuousFunction.mkOfCompact f).integrable ((nu n).map liftCone)).comp_measurable liftCone_measurable
    change (∫ q, F q ∂(M n)) = _
    dsimp [M]
    rw [integral_map liftCone_measurable.aemeasurable hF.aestronglyMeasurable,integral_smul_measure]
    have hdens := integral_withDensity_eq_integral_toReal_smul (μ := nu n)
      (f := fun z => ENNReal.ofReal (delta z)) (ENNReal.measurable_ofReal.comp hdm)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun z => F (liftCone z))
    rw [hdens]
    simp only [ENNReal.toReal_natCast]
    have he (z : NNReal × Real) : (ENNReal.ofReal (delta z)).toReal • F (liftCone z) =
        Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex))-1 := by
      rw [ENNReal.toReal_ofReal (delta_nonneg z)]
      exact hfact z
    simp_rw [he]
    rw [integral_sub hi (integrable_const _)]
    simp [Z,Complex.real_smul]
  have hlimD := compactIntegralComplex l m lam hlim F
  have hDlim : Tendsto (fun n => (↑(n+1 : Nat) : Complex)*(Z n-1)) l
      (𝓝 (∫ q, F q ∂(lam : Measure K))) := hlimD.congr' (Eventually.of_forall hD)
  have hn : Tendsto (fun n : Nat => (↑(n+1 : Nat) : Real)⁻¹) l (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := Real)).comp (tendsto_add_atTop_nat 1))).mono_left hl
  have hnC : Tendsto (fun n : Nat => (↑(n+1 : Nat) : Complex)⁻¹) l (𝓝 0) := by
    have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hn
    simpa [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast] using hh
  have hz : Tendsto Z l (𝓝 1) := by
    have hh := (hnC.mul hDlim).const_add 1
    simp only [zero_mul,add_zero] at hh
    apply hh.congr'
    filter_upwards [] with n
    have hne : (↑(n+1 : Nat) : Complex) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    ring
  have hpow := eulerLimit l Z (∫ q, F q ∂(lam : Measure K)) hz hDlim
  have hmSign : ∀ᵐ z ∂mu, if positive then 0 ≤ z.2 else z.2 ≤ 0 := by
    apply ae_iff.mpr
    have hs : MeasurableSet {z : NNReal × Real | if positive then 0 ≤ z.2 else z.2 ≤ 0} := by
      cases positive <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
        exact measurableSet_le (by fun_prop) (by fun_prop)
    rw [show {z : NNReal × Real | ¬ (if positive then 0 ≤ z.2 else z.2 ≤ 0)} =
      {z | if positive then 0 ≤ z.2 else z.2 ≤ 0}ᶜ from rfl,
      measure_compl hs (measure_ne_top _ _),measure_univ,h.2.1,tsub_self]
  have he (m' : Measure (NNReal × Real)) (hs : ∀ᵐ z ∂m', if positive then 0 ≤ z.2 else z.2 ≤ 0) :
      (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂m') =
        ∫ z, Complex.exp ((-a)*(↑(z.1 : Real) : Complex)+(if positive then -b else b)*(z.2 : Complex)) ∂m' := by
    apply integral_congr_ae
    filter_upwards [hs] with z hz
    cases positive
    · simp only [Bool.false_eq_true,if_false] at hz ⊢
      rw [abs_of_nonpos hz]; push_cast; congr 1 <;> ring
    · simp only [if_true] at hz ⊢
      rw [abs_of_nonneg hz]; congr 1 <;> ring
  have hp (n : Nat) : Z n^(n+1) =
      ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu := by
    dsimp [Z]
    rw [he _ (hnu n).2.1,he _ hmSign]
    exact ((hnu n).2.2.1 (-a) (if positive then -b else b)).symm
  exact tendsto_nhds_unique (show Tendsto (fun n => Z n^(n+1)) l
      (𝓝 (∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu)) by
    simpa [hp] using tendsto_const_nhds (x := ∫ z, Complex.exp (-a*(↑(z.1 : Real) : Complex)-b*(↑(|z.2| : Real) : Complex)) ∂mu)) hpow
