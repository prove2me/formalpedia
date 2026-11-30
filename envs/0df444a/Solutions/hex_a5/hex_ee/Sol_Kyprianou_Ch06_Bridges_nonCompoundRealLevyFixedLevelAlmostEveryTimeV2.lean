-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:12:24.056562+00:00
-- url     : https://prove2.me/submissions/978effda-8fb4-464e-9fbd-85625d61af71

import Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
import Theorems.hex_2e.hex_58.Thm_Kyprianou_Ch06_WorkerA_finiteActivityZeroDriftCP
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_5c.hex_ed.Thm_Kyprianou_Ch06_Bridges_compoundPoissonNonzeroDriftAlmostEveryTimeAtomlessV2
import Theorems.hex_f9.hex_e2.Thm_levy_foundations_compoundPoissonDriverExists
import Theorems.hex_19.hex_46.Thm_levy_foundations_compoundPoissonCharFunEqTripleExponent
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_98.hex_08.Thm_levy_foundations_sigmaFinite
import Theorems.hex_59.hex_db.Thm_Kyprianou_Ch05_levyCosineDeficitMeanSmallV1
import Theorems.hex_56.hex_c4.Thm_wiener_atom_sq_le_cesaro_measurable
import Mathlib
open MeasureTheory Set Filter ProbabilityTheory Complex Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The square of a characteristic integral is the cosine-sine squared sum. -/
private theorem squareCharacteristic {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (Z : Omega → Real)
    (hZ : Measurable Z) (u : Real) :
    (∫ w, Real.cos (u * Z w) ∂P)^2 + (∫ w, Real.sin (u * Z w) ∂P)^2 =
      ‖∫ w, Complex.exp (Complex.I * (↑(u * Z w) : Complex)) ∂P‖^2 := by
  let f : Omega → Complex := fun w => Complex.exp (Complex.I * (↑(u * Z w) : Complex))
  have hi : Integrable f P := by
    apply Integrable.of_bound (C := 1)
    · exact (show Measurable f by dsimp [f]; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun w => by
        simp [f,Complex.norm_exp,Complex.mul_re]
  have hr : (∫ w, f w ∂P).re = ∫ w, Real.cos (u * Z w) ∂P := by
    change RCLike.re (∫ w, f w ∂P) = _
    rw [← integral_re hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      simp [f,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hj : (∫ w, f w ∂P).im = ∫ w, Real.sin (u * Z w) ∂P := by
    change RCLike.im (∫ w, f w ∂P) = _
    rw [← integral_im hi]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      simp [f,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  change _ = ‖∫ w, f w ∂P‖^2
  rw [Complex.sq_norm,Complex.normSq_apply,hr,hj]
  ring

/-- A nonnegative function with finite integral has arbitrarily small Cesaro means. -/
private theorem finiteIntegralMeanSmall (f : Real → ENNReal)
    (hf : (∫⁻ u, f u ∂volume) < ⊤) (ε : ENNReal) (hε : 0 < ε) :
    ∃ R : Real, ∀ U : Real, R ≤ U →
      (∫⁻ u in Icc 0 U, f u ∂volume) * (ENNReal.ofReal U)⁻¹ ≤ ε := by
  by_cases htop : ε = ⊤
  · exact ⟨1,fun U hU => htop ▸ le_top⟩
  let C := ∫⁻ u, f u ∂volume
  have hc : C ≠ ⊤ := ne_of_lt hf
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  refine ⟨C.toReal / ε.toReal + 1,fun U hU => ?_⟩
  have hU0 : 0 < U := by
    have hh : 0 ≤ C.toReal / ε.toReal := div_nonneg ENNReal.toReal_nonneg he.le
    linarith
  have hle : C ≤ ε * ENNReal.ofReal U := by
    rw [← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hh := (div_le_iff₀ he).mp (show C.toReal / ε.toReal ≤ U by linarith)
    nlinarith
  calc
    _ ≤ C * (ENNReal.ofReal U)⁻¹ := mul_le_mul' (setLIntegral_le_lintegral _ _) le_rfl
    _ ≤ (ε * ENNReal.ofReal U) * (ENNReal.ofReal U)⁻¹ := mul_le_mul' hle le_rfl
    _ = ε := by rw [mul_assoc,ENNReal.mul_inv_cancel
      (ENNReal.ofReal_pos.mpr hU0).ne' ENNReal.ofReal_ne_top,mul_one]

/-- A fixed-time marginal is atomless when the triplet has Gaussian or infinite activity. -/
private theorem infiniteOrGaussian {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hT : IsLevyKhintchineTriplet P X b sigma2 nu)
    (h : 0 < sigma2 ∨ nu univ = ⊤) (r : NNReal) (hr : 0 < r) (x : Real) :
    P {w | X r w = x} = 0 := by
  let K (u z : Real) : Complex := Complex.exp (Complex.I * (↑(u*z) : Complex))-1-
    (if |z| < 1 then Complex.I*(↑(u*z) : Complex) else 0)
  have hKi (u : Real) : Integrable (K u) nu := hT.2.2.1 u
  have hRe (u z : Real) : (K u z).re = Real.cos (u*z)-1 := by
    by_cases hz : |z| < 1 <;> simp [K,hz,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hD (u : Real) : Integrable (fun z => 1-Real.cos (u*z)) nu := by
    have hh := ((hKi u).re).neg
    apply hh.congr
    exact Eventually.of_forall fun z => by
      change - (K u z).re = _
      rw [hRe]
      ring
  have hD0 (u : Real) : 0 ≤ ∫ z, 1-Real.cos (u*z) ∂nu :=
    integral_nonneg fun z => sub_nonneg.mpr (Real.cos_le_one _)
  have hKr (u : Real) : (∫ z, K u z ∂nu).re = -(∫ z, 1-Real.cos (u*z) ∂nu) := by
    change RCLike.re (∫ z, K u z ∂nu) = _
    rw [← integral_re (hKi u),← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      change (K u z).re = -(1-Real.cos (u*z))
      rw [hRe]
      ring
  let f (u : Real) : ENNReal := ENNReal.ofReal
    ((∫ w, Real.cos (u * X r w) ∂P)^2 + (∫ w, Real.sin (u * X r w) ∂P)^2)
  have heq (u : Real) : f u = ENNReal.ofReal
      (Real.exp (-(r : Real)*(sigma2 : Real)*u^2 - 2*(r : Real)*(∫ z, 1-Real.cos (u*z) ∂nu))) := by
    dsimp [f]
    rw [squareCharacteristic P (X r) (hX.1 r),hT.2.2.2 r u,Complex.norm_exp]
    rw [pow_two,← Real.exp_add]
    congr 2
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.add_re,Complex.sub_re,Complex.I_re,Complex.I_im,mul_zero]
    change (r : Real)*(0 - (sigma2 : Real)*u^2/2 + (∫ z, K u z ∂nu).re) +
      (r : Real)*(0 - (sigma2 : Real)*u^2/2 + (∫ z, K u z ∂nu).re) = _
    rw [hKr]
    ring
  have hSmall (ε : ENNReal) (hε : 0 < ε) : ∃ R : Real, ∀ U : Real, R ≤ U →
      (∫⁻ u in Icc 0 U, f u ∂volume) * (ENNReal.ofReal U)⁻¹ ≤ ε := by
    rcases h with hg | hj
    · let g : Real → ENNReal := fun u => ENNReal.ofReal
        (Real.exp (-(r : Real)*(sigma2 : Real)*u^2))
      have hgi : Integrable (fun u : Real => Real.exp (-(r : Real)*(sigma2 : Real)*u^2)) volume := by
        simpa only [neg_mul] using (integrable_exp_neg_mul_sq (b := (r : Real)*(sigma2 : Real)) (by positivity))
      have hgfin : (∫⁻ u, g u ∂volume) < ⊤ := by
        dsimp [g]
        rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_lt_top
      obtain ⟨R,hR⟩ := finiteIntegralMeanSmall g hgfin ε hε
      refine ⟨R,fun U hU => le_trans ?_ (hR U hU)⟩
      apply mul_le_mul' _ le_rfl
      apply lintegral_mono
      intro u
      rw [heq]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hh : 0 ≤ 2*(r : Real)*(∫ z, 1-Real.cos (u*z) ∂nu) := mul_nonneg (by positivity) (hD0 u)
      linarith
    · have hl : LevyFoundations.isLevyMeasure nu := ⟨hT.1,hT.2.1⟩
      letI : SigmaFinite nu := levy_foundations_sigmaFinite nu hl
      obtain ⟨R,hR⟩ := Kyprianou.Ch05.levyCosineDeficitMeanSmallV1 nu hj hT.1 hD (r : Real) (by exact_mod_cast hr) ε hε
      refine ⟨R,fun U hU => le_trans ?_ (hR U hU)⟩
      apply mul_le_mul' _ le_rfl
      apply lintegral_mono
      intro u
      rw [heq]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hh : 0 ≤ (r : Real)*(sigma2 : Real)*u^2 := by positivity
      linarith
  have hs : (P {w | X r w = x})^2 ≤ 0 := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hε' : 0 < (ε : ENNReal) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
    obtain ⟨U0,hU0⟩ := wiener_atom_sq_le_cesaro_measurable P (X r) (hX.1 r) x _ hε'
    obtain ⟨U1,hU1⟩ := hSmall _ hε'
    have hb := hU0 (max U0 U1) (le_max_left _ _)
    have hc := hU1 (max U0 U1) (le_max_right _ _)
    change (P {w | X r w = x})^2 ≤ _ at hb
    have hd := hb.trans (add_le_add_left hc _)
    simpa [f,ENNReal.add_halves] using hd
  by_contra hh
  exact (pow_ne_zero 2 hh) (le_antisymm hs bot_le)

/-- Finite activity with positive intensity and physical drift has matching driver marginals. -/
private theorem driverMarginals {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hT : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hsigma : sigma2 = 0) (hFinite : nu univ < ⊤) (hPositive : 0 < nu univ) :
    ∃ (Lambda : Type) (m : MeasurableSpace Lambda),
      letI : MeasurableSpace Lambda := m
      ∃ (Q : Measure Lambda) (hQ : IsProbabilityMeasure Q)
        (r : NNReal) (F : Measure Real) (tau Y : Nat → Lambda → Real),
        IsProbabilityMeasure F ∧ 0 < r ∧
        LevyFoundations.IsCompoundPoissonDriver tau Y r F Q ∧
        ∀ t : NNReal, P.map (X t) =
          Q.map (LevyFoundations.compoundPoisson
            (b - ∫ z in Ioo (-1 : Real) 1, z ∂nu) tau Y (t : Real)) := by
  obtain ⟨T,hb,hsigmaT,hnu,hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hT
  let r : NNReal := (nu univ).toNNReal
  have hrcoe : (r : ENNReal) = nu univ := ENNReal.coe_toNNReal (ne_of_lt hFinite)
  have hr : 0 < r := ENNReal.toNNReal_pos (ne_of_gt hPositive) (ne_of_lt hFinite)
  let F : Measure Real := (r : ENNReal)⁻¹ • nu
  have hF : IsProbabilityMeasure F := ⟨by
    simp [F, Measure.smul_apply, ← hrcoe, ENNReal.inv_mul_cancel, ne_of_gt hr]⟩
  letI : IsProbabilityMeasure F := hF
  have hs : nu = (r : ENNReal) • F := by
    change nu = (r : ENNReal) • ((r : ENNReal)⁻¹ • nu)
    rw [smul_smul, ENNReal.mul_inv_cancel (by simpa using ne_of_gt hr) (by simp), one_smul]
  have hlevy : LevyFoundations.isLevyMeasure ((r : ENNReal) • F) := by
    rw [← hs]
    exact ProbabilityTheory.IsLevyMeasure.isLevyMeasure_iff.mpr ⟨hT.1,hT.2.1⟩
  obtain ⟨Lambda,m,Q,tau,Y,hQ,hd⟩ := levy_foundations_compoundPoissonDriverExists r hr F
  letI : MeasurableSpace Lambda := m
  letI : IsProbabilityMeasure Q := hQ
  refine ⟨Lambda,m,Q,hQ,r,F,tau,Y,hF,hr,hd,?_⟩
  intro t
  letI : IsProbabilityMeasure (P.map (X t)) := Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable
  apply Measure.ext_of_charFun
  funext xi
  rw [hchar t xi, levy_foundations_compoundPoissonCharFunEqTripleExponent hd hr _ t hlevy xi]
  congr 1
  simp only [Kyprianou.Ch01.levyTripleExponent, LevyFoundations.exponent,
    LevyFoundations.compoundPoissonTripleGivenLevyMeasure,
    LevyFoundations.compensatedIntegrand, ProbabilityTheory.levyCompensatedIntegrand]
  rw [hb,hsigmaT,hnu,← hs,hsigma]
  have hset : {x : Real | |x| < 1} = Ioo (-1 : Real) 1 := by
    ext x
    simp [abs_lt]
  rw [hset]
  simp
  push_cast
  ring
  exact Or.inl True.intro

/-- Measurability of a compound Poisson path at a fixed time, including empty arrival sets. -/
private theorem cpMeasurable {Omega : Type} [MeasurableSpace Omega]
    (d t : Real) (tau Y : Nat → Omega → Real)
    (htau : ∀ i, Measurable (tau i)) (hY : ∀ i, Measurable (Y i)) :
    Measurable (LevyFoundations.compoundPoisson d tau Y t) := by
  classical
  let A (n : Nat) (w : Omega) := LevyFoundations.arrival tau n w
  have hA (n : Nat) : Measurable (A n) := by
    unfold A LevyFoundations.arrival
    exact Finset.measurable_sum _ (fun i _ => htau i)
  let N (w : Omega) := sInf {n : Nat | t < A n w}
  have hN : Measurable N := by
    apply measurable_to_countable'
    intro k
    by_cases hk : k = 0
    · subst k
      have he : N ⁻¹' {0} = {w | t < A 0 w} ∪ ⋂ n : Nat, {w | A n w ≤ t} := by
        ext w
        change sInf {n : Nat | t < A n w} = 0 ↔ _
        rw [Nat.sInf_eq_zero]
        simp [Set.eq_empty_iff_forall_notMem,not_lt]
      rw [he]
      exact (measurableSet_lt measurable_const (hA 0)).union
        (MeasurableSet.iInter fun n => measurableSet_le (hA n) measurable_const)
    · have he : N ⁻¹' {k} = {w | t < A k w} ∩ ⋂ n : Nat, {w | n < k → A n w ≤ t} := by
        ext w
        change sInf {n : Nat | t < A n w} = k ↔ _
        simp only [mem_inter_iff,mem_setOf_eq,mem_iInter]
        constructor
        · intro h
          have hne : ({n : Nat | t < A n w} : Set Nat).Nonempty := by
            by_contra hn
            rw [Set.not_nonempty_iff_eq_empty.mp hn,Nat.sInf_empty] at h
            exact hk h.symm
          have hmem := Nat.sInf_mem hne
          rw [h] at hmem
          refine ⟨hmem,fun n hn => ?_⟩
          by_contra hnn
          have hh := Nat.sInf_le (s := {n : Nat | t < A n w}) (not_le.mp hnn)
          omega
        · rintro ⟨hmem,hn⟩
          have hne : ({n : Nat | t < A n w} : Set Nat).Nonempty := ⟨k,hmem⟩
          have hle := Nat.sInf_le (s := {n : Nat | t < A n w}) hmem
          by_contra hneq
          have hlt : sInf {n : Nat | t < A n w} < k := lt_of_le_of_ne hle hneq
          exact (not_lt_of_ge (hn _ hlt)) (Nat.sInf_mem hne)
      rw [he]
      refine (measurableSet_lt measurable_const (hA k)).inter (MeasurableSet.iInter fun n => ?_)
      by_cases hn : n < k
      · simpa [hn] using measurableSet_le (hA n) (measurable_const (a := t))
      · simp [hn]
  let g (k : Nat) (w : Omega) := d*t + ∑ i ∈ Finset.range k, Y i w
  have hg (k : Nat) : Measurable (g k) :=
    measurable_const.add (Finset.measurable_sum _ fun i _ => hY i)
  have he : LevyFoundations.compoundPoisson d tau Y t = fun w => g (N w) w := by
    funext w
    simp [LevyFoundations.compoundPoisson,LevyFoundations.piecewisePath,LevyFoundations.jumpCount,A,N,g]
  rw [he]
  intro S hS
  have heq : (fun w => g (N w) w) ⁻¹' S = ⋃ k : Nat, (N ⁻¹' {k}) ∩ (g k ⁻¹' S) := by
    ext w
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_singleton_iff]
    constructor
    · intro hw
      exact ⟨N w,rfl,hw⟩
    · rintro ⟨k,hk,hw⟩
      simpa [hk] using hw
  rw [heq]
  exact MeasurableSet.iUnion fun k => (hN (measurableSet_singleton k)).inter (hg k hS)

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hNonCompound : ¬ IsCompoundPoissonProcess P X) (x : Real) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))), P {w | X r.toNNReal w = x} = 0 := by
  obtain ⟨b,sigma2,nu,hT⟩ := WorkerA.realLevyTripletExists P X hX
  by_cases h : 0 < sigma2 ∨ nu univ = ⊤
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    exact infiniteOrGaussian P X hX b sigma2 nu hT h r.toNNReal (Real.toNNReal_pos.mpr hr) x
  have hsigma : sigma2 = 0 := le_antisymm (le_of_not_gt (fun hh => h (Or.inl hh))) bot_le
  have hFinite : nu univ < ⊤ := lt_top_iff_ne_top.mpr (fun hh => h (Or.inr hh))
  letI : IsFiniteMeasure nu := ⟨hFinite⟩
  have hBV : (∫⁻ z in Ioo (-1 : Real) 1, ENNReal.ofReal |z| ∂nu) < ⊤ := by
    calc
      _ ≤ ∫⁻ z in Ioo (-1 : Real) 1, (1 : ENNReal) ∂nu := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := nu) measurableSet_Ioo] with z hz
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (abs_lt.mpr hz).le
      _ < ⊤ := by simp
  let d := b - ∫ z in Ioo (-1 : Real) 1, z ∂nu
  have hd : d ≠ 0 := fun hd => hNonCompound
    (WorkerA.finiteActivityZeroDriftCP P X hX b sigma2 nu hT ⟨hsigma,hBV⟩ hd hFinite)
  by_cases hzero : nu = 0
  · have hb : b ≠ 0 := by simpa [d,hzero] using hd
    have hdet (r : NNReal) : P.map (X r) = Measure.dirac (b*(r : Real)) := by
      letI : IsProbabilityMeasure (P.map (X r)) := Measure.isProbabilityMeasure_map (hX.1 r).aemeasurable
      apply Measure.ext_of_charFun
      funext u
      rw [charFun_apply_real,charFun_apply_real,integral_map (hX.1 r).aemeasurable (by fun_prop),integral_dirac]
      have he : (fun w => Complex.exp ((u : Complex)*(X r w : Complex)*Complex.I)) =
          fun w => Complex.exp (Complex.I*(↑(u*X r w) : Complex)) := by
        funext w
        congr 1
        push_cast
        ring
      rw [he,hT.2.2.2 r u,hzero,hsigma]
      simp
      congr 1
      push_cast
      ring
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    have hne : ∀ᵐ r ∂(volume : Measure Real), r ≠ x/b := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with r hrne hr
    have hr0 : 0 < r := hr
    have hh := congrArg (fun m : Measure Real => m {x}) (hdet r.toNNReal)
    rw [Measure.map_apply (hX.1 _) (measurableSet_singleton _)] at hh
    change P {w | X r.toNNReal w = x} = _ at hh
    rw [hh,Real.coe_toNNReal _ hr0.le,Measure.dirac_apply' _ (measurableSet_singleton _)]
    have hx : b*r ≠ x := by
      intro he
      apply hrne
      apply (eq_div_iff hb).mpr
      linarith
    simp [hx]
  · have hPositive : 0 < nu univ := pos_iff_ne_zero.mpr (fun hh => hzero (Measure.measure_univ_eq_zero.mp hh))
    obtain ⟨Lambda,m,Q,hQ,r,F,tau,Y,hF,hr,hdriver,hm⟩ :=
      driverMarginals P X hX b sigma2 nu hT hsigma hFinite hPositive
    letI : MeasurableSpace Lambda := m
    letI : IsProbabilityMeasure Q := hQ
    letI : IsProbabilityMeasure F := hF
    have hae := Kyprianou.Ch06.Bridges.compoundPoissonNonzeroDriftAlmostEveryTimeAtomlessV2 Q tau Y r F hdriver d x hd
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hae] with t ht ht0
    have hpos : 0 < t := ht0
    have he := congrArg (fun m : Measure Real => m {x}) (hm t.toNNReal)
    have hmeas : Measurable (LevyFoundations.compoundPoisson d tau Y (t.toNNReal : Real)) := by
      exact cpMeasurable d _ tau Y hdriver.measurable_interarrival hdriver.measurable_mark
    rw [Measure.map_apply (hX.1 _) (measurableSet_singleton _),
      Measure.map_apply hmeas (measurableSet_singleton _)] at he
    change P {w | X t.toNNReal w = x} =
      Q {w | LevyFoundations.compoundPoisson d tau Y (t.toNNReal : Real) w = x} at he
    rw [Real.coe_toNNReal _ hpos.le] at he
    exact he.trans (ht hpos)
