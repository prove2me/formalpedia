-- Prove2me | solution 1 for levyEricksonLargeJumpModelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T17:05:25.967938+00:00
-- url     : https://prove2.me/submissions/79b4da49-cfa7-4f75-892d-c51adbe1bd08

import Mathlib
import Theorems.hex_1c.hex_cb.Thm_compoundPoissonDriverNormalizedClockV2
import Theorems.hex_f9.hex_e2.Thm_levy_foundations_compoundPoissonDriverExists
import Theorems.hex_bb.hex_ea.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonDriverIsRealLevyProcess
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_ec.hex_ab.Thm_Kyprianou_Ch02_levyWholePathLawEqOfMarginalLawsV1
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Theorems.hex_1f.hex_b6.Thm_LevyStochCalc_Brownian_BrownianMotion_hasLaw_eval_readable
import Theorems.hex_5c.hex_06.Thm_Kyprianou_largeJumpProcessLevy
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_d7.hex_da.Thm_Kyprianou_Ch07_finiteMeanContinuousTimeLevyStrongLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
import Theorems.hex_34.hex_b4.Thm_Kyprianou_Ch01_compoundPoissonCharExponent
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Definitions.hex_6a.hex_1c.Def_LeanLevy_Processes_CompoundPoisson
import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_5d.hex_29.Thm_levy_foundations_compoundPoissonJumpCountLaw
import Theorems.hex_20.hex_a9.Thm_ProbabilityTheory_poissonExpectation_hasSum
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem nativeIsLevyProcessGivesMeasurableRealLevyProcessV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : NNReal → Ω → Real)
    (hm : ∀ t, Measurable (X t)) (h : ProbabilityTheory.IsLevyProcess X P) :
    Kyprianou.Ch06.IsRealLevyProcess P X := by
  refine ⟨hm, Eventually.of_forall (fun w => congrFun h.start_zero w),?_,?_,?_⟩
  · intro s t
    have hmap := (h.stationary_increments s t).map_eq
    have he : increment X 0 t = X t := by
      funext w
      change X t w - X 0 w = _
      rw [congrFun h.start_zero w]
      simp
    rw [he] at hmap
    exact hmap
  · intro n ts hts A hA
    have hi := h.indep_increments n ts hts.monotone
    have hi' : iIndepFun (fun i : Fin n => fun w => X (ts i.succ) w - X (ts i.castSucc) w) P := hi
    have hh := hi'.measure_inter_preimage_eq_mul Finset.univ (sets := A) (fun i _ => hA i)
    have hs : (⋂ i ∈ (Finset.univ : Finset (Fin n)),
        (fun w => X (ts i.succ) w - X (ts i.castSucc) w) ⁻¹' A i) =
        {w | ∀ i : Fin n, X (ts i.succ) w - X (ts i.castSucc) w ∈ A i} := by
      ext w
      simp only [mem_iInter, Finset.mem_univ, true_implies, mem_preimage, mem_ofPred_eq]
    rw [hs] at hh
    exact hh
  · filter_upwards [h.cadlag_ae] with w hw
    intro t
    exact ⟨(hw t).1,Or.inr (hw t).2⟩

theorem nativeLevyFiniteMomentNormalisedBoundV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → Real) (hm : ∀ t, Measurable (X t))
    (h : ProbabilityTheory.IsLevyProcess X P) (hInt : Integrable (X 1) P) :
    ∀ᵐ w ∂P, ∃ K : Real, ∀ᶠ t : NNReal in atTop, |X t w / (t:Real)| ≤ K := by
  have hlln := Kyprianou.Ch07.finiteMeanContinuousTimeLevyStrongLaw P X
    (nativeIsLevyProcessGivesMeasurableRealLevyProcessV2 P X hm h) hInt.abs
  filter_upwards [hlln] with w hw
  let q := |∫ w, X 1 w ∂ P|
  have hab : Tendsto (fun t : NNReal => |X t w / (t:Real)|) atTop (nhds q) :=
    continuous_abs.continuousAt.tendsto.comp hw
  have ht := hab.eventually (gt_mem_nhds (show q < q+1 by linarith))
  exact ⟨q+1, ht.mono fun _ hh => hh.le⟩


theorem realNativeMarginalsDetermineWholeLawV3
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (Z : NNReal → Ξ → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) (hZ : IsLevyProcess Z Q)
    (hM : ∀ t, P.map (X t) = Q.map (Z t)) :
    P.map (fun w t => X t w) = Q.map (fun w t => Z t w) := by
  have ha := Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hX.2.1
  let U : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
  have hu : IsLevyProcess U P :=
    Kyprianou.Ch06.realLevyComponentsToPublished P X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2
  calc
    _ = P.map (fun w t => U t w) := (Measure.map_congr (ha.mono fun w hw => funext hw)).symm
    _ = _ := Kyprianou.Ch02.levyWholePathLawEqOfMarginalLawsV1 P Q U Z hu hZ
      (fun t => (Measure.map_congr (ha.mono fun w hw => hw t)).trans (hM t))

theorem sourceLevyItoFiniteRemainderAndActualLargeJumpsV3
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (σ2 : NNReal) (nu : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b σ2 nu) :
    ∃ (Ξ : Type) (m : MeasurableSpace Ξ),
      letI := m
      ∃ (Q : Measure Ξ) (pQ : IsProbabilityMeasure Q), letI := pQ
      ∃ (R L : NNReal → Ξ → ℝ),
        (∀ t, Measurable (R t)) ∧ IsLevyProcess L Q ∧
        IndepFun (fun w t => R t w) (fun w t => L t w) Q ∧
        Integrable (R 1) Q ∧
        (∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun s => R s w) (Ici t) t) ∧
        (∀ᵐ w ∂Q, ∃ K : ℝ, ∀ᶠ t : NNReal in atTop, |R t w/(t:ℝ)| ≤ K) ∧
        P.map (fun w t => X t w) = Q.map (fun w t => R t w + L t w) ∧
        ∀ t : NNReal, ∀ ξ : ℝ, charFun (Q.map (L t)) ξ =
        Complex.exp (((t:ℝ):ℂ) * ∫ x in {x : ℝ | 1 ≤ |x|},
          (Complex.exp (Complex.I * (((ξ*x : ℝ):ℂ))) - 1) ∂nu) := by
  classical
  obtain ⟨T,hb,hv,hπ,hChar⟩ := Kyprianou.Ch06.Bridges.tripletToPublished P X b σ2 nu hX.1 hT
  obtain ⟨b0,s0,pi0,hπ0⟩ := T
  change b0 = b at hb
  change s0 = σ2 at hv
  change pi0 = nu at hπ
  subst b0 s0 pi0
  let σ := NNReal.sqrt σ2
  have hσ : σ^2=σ2 := NNReal.sq_sqrt σ2
  obtain ⟨si,Ξ,m,Q,pQ,B,N,G,L,S,ℱ,hG,hL,hGl,hLl,hSl,_,hMart,hLp,hSpath,
    hSc,hI,hTot,hTc⟩ := Kyprianou.levyItoDecompositionCorrected (-b) σ nu hπ0
  letI : SigmaFinite nu := si
  letI : MeasurableSpace Ξ := m
  letI : IsProbabilityMeasure Q := pQ
  have hGm (t : NNReal) : Measurable (G t) := by
    rw [show G t = fun w => (σ:ℝ) * B.W (t : ℝ) w - (-b) * (t : ℝ) from funext (hG t)]
    exact (measurable_const.mul (B.measurable_eval _)).sub measurable_const
  have hSm (t : NNReal) : Measurable (S t) :=
    ((hMart.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hGI : Integrable (G 1) Q := by
    obtain ⟨_,hWL⟩ := LevyStochCalc.Brownian.BrownianMotion.hasLaw_eval_readable B (1:NNReal)
    have hW : Integrable (B.W ((1:NNReal):ℝ)) Q := by
      have hm : Integrable id (Q.map (B.W ((1:NNReal):ℝ))) := by
        rw [hWL]
        exact (ProbabilityTheory.memLp_id_gaussianReal (1:NNReal)).integrable (by norm_num)
      exact (integrable_map_measure (by fun_prop) (B.measurable_eval _).aemeasurable).mp hm
    rw [show G 1 = fun w => (σ:ℝ) * B.W ((1:NNReal):ℝ) w - (-b) * ((1:NNReal):ℝ) from funext (hG 1)]
    exact (hW.const_mul _).sub (integrable_const _)
  have hSI : Integrable (S 1) Q := (hLp 1).integrable (by norm_num)
  let R (t : NNReal) (w : Ξ) := G t w + S t w
  have hRm (t : NNReal) : Measurable (R t) := (hGm t).add (hSm t)
  have hRl : ∀ᵐ w ∂Q, ∀ t, ContinuousWithinAt (fun s => R s w) (Ici t) t := by
    filter_upwards [hGl.cadlag_ae,hSl.cadlag_ae] with w hg hs t
    exact ((hg t).1).add (hs t).1
  have hRb : ∀ᵐ w ∂Q, ∃ K : ℝ, ∀ᶠ t : NNReal in atTop, |R t w/(t:ℝ)| ≤ K := by
    filter_upwards [nativeLevyFiniteMomentNormalisedBoundV2 Q G hGm hGl hGI,
      nativeLevyFiniteMomentNormalisedBoundV2 Q S hSm hSl hSI] with w hg hs
    obtain ⟨a,ha⟩ := hg
    obtain ⟨c,hc⟩ := hs
    refine ⟨a+c,?_⟩
    filter_upwards [ha,hc] with t ht ht'
    dsimp only [R]
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add ht ht')
  let f : Fin 3 → Ξ → NNReal → ℝ := fun i w t =>
    if i = 0 then G t w else if i = 1 then L t w else S t w
  have hf (i : Fin 3) : AEMeasurable (f i) Q := by
    fin_cases i
    · exact Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q G hGl
    · exact Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q L hLl
    · exact Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q S hSl
  have hIf : iIndepFun f Q := hI
  have hIR := hIf.indepFun_finsetSum_of_notMem₀ hf (s := ({0,2} : Finset (Fin 3)))
    (i := 1) (by decide)
  rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)] at hIR
  refine ⟨Ξ,m,Q,pQ,R,L,hRm,hLl,hIR,hGI.add hSI,hRl,hRb,?_,?_⟩
  · let Z : NNReal → Ξ → ℝ := fun t w => G t w + L t w + S t w
    have hLaw : ∀ t : NNReal, P.map (X t) = Q.map (Z t) := by
      intro t
      have hz := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q Z hTot
      have hm : AEMeasurable (Z t) Q := (measurable_pi_apply t).comp_aemeasurable hz
      letI : IsProbabilityMeasure (P.map (X t)) := Measure.isProbabilityMeasure_map (hX.1 t).aemeasurable
      letI : IsProbabilityMeasure (Q.map (Z t)) := Measure.isProbabilityMeasure_map hm
      apply Measure.ext_of_charFun
      funext ξ
      rw [hChar]
      simpa only [Z,neg_neg,hσ] using (hTc t ξ).symm
    refine (realNativeMarginalsDetermineWholeLawV3 P Q X Z hX hTot hLaw).trans ?_
    congr 1
    funext w t
    simp only [R,Z]
    ring
  · intro t ξ
    rw [show L t = Kyprianou.largeJumpProcess Q nu N t from funext (hL t)]
    exact (Kyprianou.largeJumpProcessLevy Q nu hπ0 N).2 t ξ
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem largeJumpIntegralEqualsRateTimesNormalisedCharV3
    (M F : Measure ℝ) [IsProbabilityMeasure F] (r : NNReal)
    (hM : M = (r : ENNReal) • F) (ξ : ℝ) :
    (∫ x, (Complex.exp (Complex.I * (((ξ*x : ℝ):ℂ))) - 1) ∂M) =
      ((r:ℝ):ℂ) * (charFun F ξ - 1) := by
  let f : ℝ → ℂ := fun x => Complex.exp (Complex.I * (((ξ*x : ℝ):ℂ)))
  have hn (x : ℝ) : ‖f x‖ = 1 := by
    dsimp [f]
    rw [Complex.norm_exp]
    simp
  have hf : Integrable f F := by
    apply (integrable_const (1:ℝ)).mono' (show AEStronglyMeasurable f F by dsimp [f]; fun_prop)
    exact ae_of_all F (fun x => (hn x).le)
  have hφ : (∫ x, f x ∂F) = charFun F ξ := by
    rw [charFun_apply_real]
    congr 1
    funext x
    dsimp [f]
    congr 1
    push_cast
    ring
  rw [hM,integral_smul_measure]
  change (r : ℝ) • (∫ x, f x - 1 ∂F) = _
  rw [integral_sub hf (integrable_const _), integral_const,probReal_univ,one_smul,hφ]
  simp [Complex.real_smul]

theorem sameLargeJumpCharGivesCompoundPoissonMarginalV3
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (Q : Measure Ξ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (L : NNReal → Ω → ℝ) (hL : ∀ t, AEMeasurable (L t) P)
    (τ W : Nat → Ξ → ℝ) (r : NNReal) (hr : 0 < r)
    (F M : Measure ℝ) [IsProbabilityMeasure F] (hF : F {0} = 0)
    (hd : IsCompoundPoissonDriver τ W r F Q)
    (hM : M = (r : ENNReal) • F)
    (hCP : ∀ t : NNReal, Measurable (compoundPoisson 0 τ W (t : ℝ)))
    (hLK : ∀ (t : NNReal) (ξ : ℝ), charFun (P.map (L t)) ξ =
       Complex.exp (((t:ℝ):ℂ) * ∫ x, (Complex.exp (Complex.I * (((ξ*x : ℝ):ℂ))) - 1) ∂M)) :
    ∀ t : NNReal, P.map (L t) = Q.map (compoundPoisson 0 τ W (t:ℝ)) := by
  intro t
  letI : IsProbabilityMeasure (P.map (L t)) := Measure.isProbabilityMeasure_map (hL t)
  letI : IsProbabilityMeasure (Q.map (compoundPoisson 0 τ W (t:ℝ))) :=
    Measure.isProbabilityMeasure_map (hCP t).aemeasurable
  apply Measure.ext_of_charFun
  funext ξ
  rw [hLK,largeJumpIntegralEqualsRateTimesNormalisedCharV3 M F r hM ξ,
    Kyprianou.Ch01.compoundPoissonCharExponent Q F τ W r hd hr hF 0 t ξ]
  simp
open MeasureTheory ProbabilityTheory Kyprianou.Ch07 Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem infinitePositivePartNeedsInfiniteComponentV3
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (R L : Ω → ℝ)
    (hR : Integrable R P) (hL : AEMeasurable L P)
    (hu : (∫⁻ w, ENNReal.ofReal (R w + L w) ∂P) = ⊤) :
    (∫⁻ w, ENNReal.ofReal (L w) ∂P) = ⊤ := by
  by_contra h
  have hAbs : (∫⁻ w, ENNReal.ofReal |R w| ∂P) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hR.abs (ae_of_all P fun w => abs_nonneg (R w))]
    exact ENNReal.ofReal_lt_top
  have hle : (∫⁻ w, ENNReal.ofReal (R w + L w) ∂P) ≤
      (∫⁻ w, ENNReal.ofReal |R w| ∂P) + ∫⁻ w, ENNReal.ofReal (L w) ∂P := by
    have hm : AEMeasurable (fun w => ENNReal.ofReal |R w|) P := ENNReal.measurable_ofReal.comp_aemeasurable hR.abs.aemeasurable
    rw [← lintegral_add_left' hm]
    apply lintegral_mono
    intro w
    have hh : ENNReal.ofReal (R w+L w) ≤ ENNReal.ofReal (R w)+ENNReal.ofReal (L w) := ENNReal.ofReal_add_le
    exact hh.trans (add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self (R w))) le_rfl)
  exact (lt_top_iff_ne_top.mp (hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨hAbs,lt_top_iff_ne_top.mpr h⟩))) hu

theorem timeOneUndefinedPartsTransferToLargeComponentV3
    {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] (P : Measure Ω) (Q : Measure Ξ)
    (X : NNReal → Ω → ℝ) (R L : NNReal → Ξ → ℝ)
    (hX : Measurable (fun w t => X t w)) (hR : ∀ t, Measurable (R t))
    (hL : AEMeasurable (fun w t => L t w) Q)
    (hRI : Integrable (R 1) Q)
    (hLaw : P.map (fun w t => X t w) = Q.map (fun w t => R t w + L t w))
    (hU : HasUndefinedLevyMean P X) :
    (∫⁻ w, ENNReal.ofReal (L 1 w) ∂Q) = ⊤ ∧
    (∫⁻ w, ENNReal.ofReal (-L 1 w) ∂Q) = ⊤ := by
  have hrp : Measurable (fun w t => R t w) := measurable_pi_iff.mpr hR
  have hz : AEMeasurable (fun w t => R t w + L t w) Q := hrp.aemeasurable.add hL
  have hm : AEMeasurable (L 1) Q := (measurable_pi_apply 1).comp_aemeasurable hL
  have hp (f : ℝ → ENNReal) (hf : Measurable f) :
      (∫⁻ w, f (X 1 w) ∂P) = ∫⁻ w, f (R 1 w + L 1 w) ∂Q := by
    let g (u : NNReal → ℝ) := f (u 1)
    have hg : Measurable g := hf.comp (measurable_pi_apply 1)
    have w := congrArg (fun ν : Measure (NNReal → ℝ) => ∫⁻ z, g z ∂ν) hLaw
    rw [lintegral_map hg hX, lintegral_map' hg.aemeasurable hz] at w
    exact w
  constructor
  · apply infinitePositivePartNeedsInfiniteComponentV3 Q (R 1) (L 1) hRI hm
    exact (hp ENNReal.ofReal ENNReal.measurable_ofReal).symm.trans hU.1
  · apply infinitePositivePartNeedsInfiniteComponentV3 Q (fun w => -R 1 w) (fun w => -L 1 w) hRI.neg hm.neg
    have hh := (hp (fun z => ENNReal.ofReal (-z)) (ENNReal.measurable_ofReal.comp measurable_neg)).symm.trans hU.2
    simpa only [neg_add_rev,add_comm] using hh
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
section counts
variable {Ω : Type} [MeasurableSpace Ω] {τ Y : ℕ → Ω → ℝ} {r : ℝ≥0} {ν' : Measure ℝ}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem driverInterarrivalMarkSequenceIndependentV3 (hd : IsCompoundPoissonDriver τ Y r ν' μ) :
    IndepFun (fun ω n => τ n ω) (fun ω n => Y n ω) μ := by
  classical
  have hmeas : ∀ i, Measurable (Sum.elim τ Y i) := by
    rintro (n | n)
    · exact hd.measurable_interarrival n
    · exact hd.measurable_mark n
  refine IndepFun.process_indepFun_process hd.measurable_interarrival hd.measurable_mark ?_
  intro I J
  set eL : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inl, Sum.inl_injective⟩ with heL
  set eR : ℕ ↪ ℕ ⊕ ℕ := ⟨Sum.inr, Sum.inr_injective⟩ with heR
  have hdisj : Disjoint (I.map eL) (J.map eR) := by
    rw [Finset.disjoint_left]
    rintro x hxL hxR
    rw [Finset.mem_map] at hxL hxR
    obtain ⟨a, -, rfl⟩ := hxL
    obtain ⟨c, -, hc⟩ := hxR
    exact Sum.inr_ne_inl hc
  have key := hd.indep.indepFun_finset (I.map eL) (J.map eR) hdisj hmeas
  have φmeas : Measurable
      (fun (g : (I.map eL) → ℝ) (i : I) => g ⟨Sum.inl (i : ℕ), Finset.mem_map_of_mem eL i.2⟩) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have ψmeas : Measurable
      (fun (g : (J.map eR) → ℝ) (j : J) => g ⟨Sum.inr (j : ℕ), Finset.mem_map_of_mem eR j.2⟩) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact key.comp φmeas ψmeas


theorem driverJumpCountIndependentMarksAndExpectedCountV3
    (hd : IsCompoundPoissonDriver τ Y r ν' μ) (hr : 0 < r) (t : NNReal) :
    let N (ω : Ω) := jumpCount (fun n => arrival τ n ω) (t:ℝ)
    Measurable N ∧ IndepFun N (fun ω n => Y n ω) μ ∧
      (∫⁻ ω, (N ω : ENNReal) ∂μ) = (r:ENNReal) * t := by
  let N (ω : Ω) := jumpCount (fun n => arrival τ n ω) (t:ℝ)
  have hN : Measurable N := AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public τ hd.measurable_interarrival _
  have hφ : Measurable (fun g : ℕ → ℝ =>
      jumpCount (fun n => arrival (fun m ω' => ω' m) n g) (t : ℝ)) :=
    AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public (fun m (w : ℕ → ℝ) => w m) (fun m => measurable_pi_apply m) (t : ℝ)
  refine ⟨hN,(driverInterarrivalMarkSequenceIndependentV3 hd).comp hφ measurable_id,?_⟩
  change (∫⁻ ω, (N ω : ENNReal) ∂μ) = _
  have hdlf : LevyFoundations.IsCompoundPoissonDriver τ Y r ν' μ :=
    ⟨hd.measurable_interarrival,hd.measurable_mark,hd.indep,hd.law_interarrival,hd.law_mark⟩
  have hl : μ.map N = poissonMeasure (r*t) := levy_foundations_compoundPoissonJumpCountLaw hdlf hr t
  rw [← lintegral_map (f := fun n : Nat => (n:ENNReal)) (measurable_of_countable _) hN,hl]
  rw [lintegral_countable']
  let ν := poissonMeasure (r*t)
  have hs := poissonExpectation_hasSum (r*t)
  have he (n : ℕ) : (n:ENNReal) * ν {n} = ENNReal.ofReal ((n:ℝ)*ν.real {n}) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
      Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change (∑' n : ℕ, (n:ENNReal) * ν {n}) = _
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable,hs.tsum_eq]
  simp

end counts

theorem nonnegativeIndependentStoppedSumLintegralV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Nat) (V : Nat → Ω → ENNReal)
    (hN : Measurable N) (hV : ∀ i, Measurable (V i))
    (hI : ∀ i, IndepFun N (V i) P)
    (hM : ∀ i, (∫⁻ w, V i w ∂P) = ∫⁻ w, V 0 w ∂P) :
    (∫⁻ w, ∑ i ∈ Finset.range (N w), V i w ∂ P) =
      (∫⁻ w, (N w : ENNReal) ∂ P) * ∫⁻ w, V 0 w ∂ P := by
  classical
  let A : Nat → Set Ω := fun i => {w | i < N w}
  have hA (i : Nat) : MeasurableSet (A i) := measurableSet_lt measurable_const hN
  let u (i : Nat) : Ω → ENNReal := (A i).indicator 1
  have hu (i : Nat) : Measurable (u i) := measurable_const.indicator (hA i)
  have he (w : Ω) : (∑ i ∈ Finset.range (N w), V i w) = ∑' i, u i w * V i w := by
    rw [tsum_eq_sum (s := Finset.range (N w))]
    · refine Finset.sum_congr rfl ?_
      intro i hi
      have hwi : w ∈ A i := Finset.mem_range.mp hi
      simp [u, indicator_of_mem hwi]
    · intro i hi
      have hwi : w ∉ A i := fun hh => hi (Finset.mem_range.mpr hh)
      simp [u, indicator_of_notMem hwi]
  have hen (w : Ω) : (N w : ENNReal) = ∑' i, u i w := by
    rw [tsum_eq_sum (s := Finset.range (N w))]
    · have eq : ∀ i ∈ Finset.range (N w), u i w = 1 := by
        intro i hi
        have hwi : w ∈ A i := Finset.mem_range.mp hi
        simp [u, indicator_of_mem hwi]
      rw [Finset.sum_congr rfl eq]
      simp
    · intro i hi
      have hwi : w ∉ A i := fun hh => hi (Finset.mem_range.mpr hh)
      simp [u, indicator_of_notMem hwi]
  simp_rw [he, hen]
  change (∫⁻ w, ∑' i, (u i * V i) w ∂P) = _
  rw [lintegral_tsum (fun i => ((hu i).mul (hV i)).aemeasurable),
      lintegral_tsum (fun i => (hu i).aemeasurable), ← ENNReal.tsum_mul_right]
  congr 1
  funext i
  have hf : Measurable (fun n : Nat => (Set.Ioi i).indicator (fun _ => (1:ENNReal)) n) :=
    measurable_const.indicator measurableSet_Ioi
  have hii : IndepFun (u i) (V i) P := (hI i).comp hf measurable_id
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hu i) (hV i) hii,hM]


theorem finiteCompoundPoissonSubadditiveMarkBoundV3
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ W : ℕ → Ω → ℝ) (r : NNReal) (hr : 0 < r) (F : Measure ℝ)
    (hd : IsCompoundPoissonDriver τ W r F P) (f : ℝ → ENNReal)
    (hm : Measurable f) (hz : f 0 = 0) (ha : ∀ x y, f (x+y) ≤ f x + f y) :
    (∫⁻ w, f (compoundPoisson 0 τ W 1 w) ∂P) ≤
      (r:ENNReal) * ∫⁻ y, f y ∂F := by
  let N (w : Ω) := jumpCount (fun i => arrival τ i w) 1
  obtain ⟨hN,hI,hE⟩ := driverJumpCountIndependentMarksAndExpectedCountV3 hd hr 1
  change (∫⁻ w, (N w : ENNReal) ∂P) = (r:ENNReal) * (1:NNReal) at hE
  let V (i : Nat) (w : Ω) := f (W i w)
  have hM (i : Nat) : (∫⁻ w, V i w ∂P) = ∫⁻ y, f y ∂F := by
    change (∫⁻ w, f (W i w) ∂P) = _
    rw [← lintegral_map hm (hd.measurable_mark i), (hd.law_mark i).map_eq]
  have hi (i : Nat) : IndepFun N (V i) P :=
    hI.comp measurable_id (hm.comp (measurable_pi_apply i))
  have hs (w : Ω) (n : Nat) : f (∑ i ∈ Finset.range n, W i w) ≤ ∑ i ∈ Finset.range n, V i w := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      exact (ha _ _).trans (add_le_add ih (le_rfl : f (W n w) ≤ V n w))
  calc
    _ ≤ (∫⁻ w, ∑ i ∈ Finset.range (N w), V i w ∂P) := by
      apply lintegral_mono
      intro w
      simpa only [compoundPoisson,piecewisePath,zero_mul,add_zero,zero_add,N] using hs w (N w)
    _ = _ := by
      rw [nonnegativeIndependentStoppedSumLintegralV2 P N V hN (fun i => hm.comp (hd.measurable_mark i))
        hi (fun i => (hM i).trans (hM 0).symm),hM,hE]
      simp

theorem undefinedCompoundPoissonTimeOneRequiresUndefinedMarksV3
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ W : ℕ → Ω → ℝ) (r : NNReal) (hr : 0 < r) (F : Measure ℝ)
    (hd : IsCompoundPoissonDriver τ W r F P)
    (hp : (∫⁻ w, ENNReal.ofReal (compoundPoisson 0 τ W 1 w) ∂P) = ⊤)
    (hn : (∫⁻ w, ENNReal.ofReal (-compoundPoisson 0 τ W 1 w) ∂P) = ⊤) :
    Kyprianou.Ch07.HasUndefinedIIDMarkMean F := by
  have run (f : ℝ → ENNReal) (hm : Measurable f) (hz : f 0 = 0)
      (ha : ∀ x y, f (x+y) ≤ f x + f y)
      (hh : (∫⁻ w, f (compoundPoisson 0 τ W 1 w) ∂P) = ⊤) :
      (∫⁻ y, f y ∂F) = ⊤ := by
    by_contra he
    have hle := finiteCompoundPoissonSubadditiveMarkBoundV3 P τ W r hr F hd f hm hz ha
    rw [hh] at hle
    exact (not_le_of_gt (ENNReal.mul_lt_top (by simp) (lt_top_iff_ne_top.mpr he))) hle
  refine ⟨run ENNReal.ofReal ENNReal.measurable_ofReal (by simp) (fun _ _ => ENNReal.ofReal_add_le) hp,?_⟩
  apply run (fun x => ENNReal.ofReal (-x)) (ENNReal.measurable_ofReal.comp measurable_neg) (by simp) _ hn
  intro x y
  simpa only [neg_add_rev,add_comm] using (show ENNReal.ofReal (-x + -y) ≤ ENNReal.ofReal (-x) + ENNReal.ofReal (-y) from ENNReal.ofReal_add_le)
open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option autoImplicit false

theorem independentLevyComponentReplacementLawV2
    {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) (Q : Measure Xi) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R L : NNReal → Omega → Real) (C : NNReal → Xi → Real)
    (hR : ∀ t, Measurable (R t)) (hL : ∀ t, Measurable (L t))
    (hC : ∀ t, Measurable (C t))
    (hI : IndepFun (fun w t => R t w) (fun w t => L t w) P)
    (hLaw : P.map (fun w t => L t w) = Q.map (fun w t => C t w)) :
    P.map (fun w t => R t w + L t w) =
      (P.prod Q).map (fun w t => R t w.1 + C t w.2) := by
  let r : Omega → NNReal → Real := fun w t => R t w
  let l : Omega → NNReal → Real := fun w t => L t w
  let c : Xi → NNReal → Real := fun w t => C t w
  let plus : (NNReal → Real) × (NNReal → Real) → NNReal → Real := fun p t => p.1 t + p.2 t
  have hr : Measurable r := measurable_pi_iff.2 hR
  have hl : Measurable l := measurable_pi_iff.2 hL
  have hc : Measurable c := measurable_pi_iff.2 hC
  have hp : Measurable plus := measurable_pi_iff.2 fun t =>
    ((measurable_pi_apply t).comp measurable_fst).add ((measurable_pi_apply t).comp measurable_snd)
  have hm := hI.map_prod_eq_prod_map_map hr.aemeasurable hl.aemeasurable
  change P.map (fun w => (r w,l w)) = (P.map r).prod (P.map l) at hm
  have hn : (P.prod Q).map (Prod.map r c) = (P.map r).prod (Q.map c) :=
    (Measure.map_prod_map P Q hr hc).symm
  change P.map (plus ∘ (fun w => (r w,l w))) = (P.prod Q).map (plus ∘ Prod.map r c)
  rw [← Measure.map_map hp (hr.prodMk hl), ← Measure.map_map hp (hr.prodMap hc),hm,hn,
    show P.map l = Q.map c from hLaw]


open Set Filter
theorem iidInputsPreservedUnderAdditionalIndependentSampleV3
    {A B I : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : I → B → ℝ) (hf : iIndepFun f Q) :
    iIndepFun (fun i (z : A × B) => f i z.2) (P.prod Q) := by
  have hp (D : Set B) : (P.prod Q) (Prod.snd ⁻¹' D) = Q D := by
    rw [show Prod.snd ⁻¹' D = (univ : Set A) ×ˢ D from by ext z; simp,
      Measure.prod_prod,measure_univ,one_mul]
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro J sets hs
  have hi := hf.measure_inter_preimage_eq_mul J hs
  have hA : (⋂ i ∈ J, (fun z : A × B => f i z.2) ⁻¹' sets i) =
      Prod.snd ⁻¹' (⋂ i ∈ J, f i ⁻¹' sets i) := by ext z; simp
  rw [hA,hp,hi]
  exact Finset.prod_congr rfl fun i _ => (hp (f i ⁻¹' sets i)).symm

theorem compoundPoissonDriverLiftRightV3
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (τ W : Nat → B → ℝ) (r : NNReal) (F : Measure ℝ)
    (hd : IsCompoundPoissonDriver τ W r F Q) :
    IsCompoundPoissonDriver (fun n (z : A × B) => τ n z.2) (fun n z => W n z.2) r F (P.prod Q) := by
  have hs : Measure.map (Prod.snd : A × B → B) (P.prod Q) = Q := by
    ext D hD
    rw [Measure.map_apply measurable_snd hD,show Prod.snd ⁻¹' D = (univ : Set A) ×ˢ D from by ext z; simp,
      Measure.prod_prod,measure_univ,one_mul]
  have hl (f : B → ℝ) (hm : Measurable f) : (P.prod Q).map (fun z => f z.2) = Q.map f := by
    change (P.prod Q).map (f ∘ Prod.snd) = _
    rw [← Measure.map_map hm measurable_snd,hs]
  refine ⟨fun n => (hd.measurable_interarrival n).comp measurable_snd,
    fun n => (hd.measurable_mark n).comp measurable_snd,?_,?_,?_⟩
  · have hi := iidInputsPreservedUnderAdditionalIndependentSampleV3 P Q (Sum.elim τ W) hd.indep
    have he : (fun i (z : A × B) => Sum.elim τ W i z.2) =
        Sum.elim (fun n (z : A × B) => τ n z.2) (fun n z => W n z.2) := by
      funext i z
      cases i <;> rfl
    rwa [he] at hi
  · intro n
    exact ⟨((hd.measurable_interarrival n).comp measurable_snd).aemeasurable,
      (hl _ (hd.measurable_interarrival n)).trans (hd.law_interarrival n).map_eq⟩
  · intro n
    exact ⟨((hd.measurable_mark n).comp measurable_snd).aemeasurable,
      (hl _ (hd.measurable_mark n)).trans (hd.law_mark n).map_eq⟩

theorem independentLargePathReplacementUnderAEMeasurableOriginalV3
    {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (Q : Measure B) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (R L : NNReal → A → ℝ) (C : NNReal → B → ℝ) (hR : ∀ t,Measurable (R t))
    (hL : AEMeasurable (fun w t => L t w) P) (hC : ∀ t,Measurable (C t))
    (hi : IndepFun (fun w t => R t w) (fun w t => L t w) P)
    (hl : P.map (fun w t => L t w) = Q.map (fun w t => C t w)) :
    P.map (fun w t => R t w + L t w) = (P.prod Q).map (fun w t => C t w.2 + R t w.1) := by
  let l := hL.mk (fun w t => L t w)
  have hm : Measurable l := hL.measurable_mk
  have he : (fun w t => L t w) =ᵐ[P] l := hL.ae_eq_mk
  let L' (t : NNReal) (w : A) := l w t
  have hL' (t : NNReal) : Measurable (L' t) := (measurable_pi_apply t).comp hm
  have hI' : IndepFun (fun w t => R t w) (fun w t => L' t w) P :=
    hi.congr Filter.EventuallyEq.rfl he
  have hLaw' : P.map (fun w t => L' t w) = Q.map (fun w t => C t w) :=
    (Measure.map_congr he).symm.trans hl
  have hsum : (fun w t => R t w + L t w) =ᵐ[P] (fun w t => R t w + L' t w) := by
    filter_upwards [he] with w hw
    funext t
    rw [show L t w = L' t w from congrFun hw t]
  rw [Measure.map_congr hsum,independentLevyComponentReplacementLawV2 P Q R L' C hR hL' hC hI' hLaw']
  congr 1
  funext w t
  exact add_comm _ _
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped NNReal ENNReal Topology
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUndefined : HasUndefinedLevyMean P X) :
    let M := Pi.restrict {z : Real | 1 ≤ |z|}
    ∃ (Xi : Type) (hmXi : MeasurableSpace Xi),
      letI := hmXi
      ∃ (Q : Measure Xi) (hQ : IsProbabilityMeasure Q),
        letI := hQ
        ∃ (Y : NNReal → Xi → Real) (W : Nat → Xi → Real),
          (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧
          (∀ᵐ w ∂ P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
          (∀ᵐ w ∂ Q, ∀ t, ContinuousWithinAt (fun s => Y s w) (Ici t) t) ∧
          P.map (fun w t => X t w) = Q.map (fun w t => Y t w) ∧
          (∀ n, Measurable (W n)) ∧ iIndepFun W Q ∧
          (∀ n, Q.map (W n) = Q.map (W 0)) ∧
          Q.map (W 0) = (M univ)⁻¹ • M ∧ HasUndefinedIIDMarkMean (Q.map (W 0)) ∧
          (∀ᵐ w ∂ Q, ∃ (N : NNReal → Nat) (T : Nat → NNReal) (g r : NNReal → Real)
            (c K : Real), 0<c ∧ Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧
            (∀ n, N (T n) = n) ∧ (∀ᶠ t in atTop, c ≤ g t) ∧ (∀ᶠ t in atTop, |r t| ≤ K) ∧
            ∀ t, Y t w/(t:Real) = g t * iidMarkAverage W (N t) w + r t) := by
  classical
  let C := {z : Real | 1 ≤ |z|}
  let M := Pi.restrict C
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_id.abs
  have hMass : Pi C < ⊤ := by
    have hcomp : Pi C ≤ ∫⁻ x : Real, ENNReal.ofReal (min 1 (x ^ 2)) ∂ Pi := by
      calc
        Pi C = ∫⁻ _ : Real in C,(1:ENNReal) ∂ Pi := by
          rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
        _ = ∫⁻ x : Real,C.indicator (fun _ => (1:ENNReal)) x ∂ Pi :=
          (lintegral_indicator hC (fun _ : Real => (1:ENNReal))).symm
        _ ≤ _ := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ C
          · have ha : 1 ≤ |x| := hx
            have hx2 : 1 ≤ x ^ 2 := by
              rw [← sq_abs]
              nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by positivity : 0 ≤ |x|+1)]
            change C.indicator (fun _ => (1:ENNReal)) x ≤ ENNReal.ofReal (min 1 (x^2))
            rw [Set.indicator_of_mem hx,min_eq_left hx2,ENNReal.ofReal_one]
          · rw [Set.indicator_of_notMem hx]
            exact bot_le
    exact hcomp.trans_lt hTriplet.2.1
  obtain ⟨A,mA,Q0,p0,R,L,hRm,hLl,hI,hRI,hRrc,hRb,hOrig,hLK⟩ :=
    sourceLevyItoFiniteRemainderAndActualLargeJumpsV3 P X b sigma2 Pi hX hTriplet
  letI : MeasurableSpace A := mA
  letI : IsProbabilityMeasure Q0 := p0
  have hLpath := Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 Q0 L hLl
  have hLm (t : NNReal) : AEMeasurable (L t) Q0 := (measurable_pi_apply t).comp_aemeasurable hLpath
  have hLinf := timeOneUndefinedPartsTransferToLargeComponentV3 P Q0 X R L
    (measurable_pi_iff.mpr hX.1) hRm hLpath hRI hOrig hUndefined
  have hLK' : ∀ (t : NNReal) (ξ : ℝ), charFun (Q0.map (L t)) ξ =
      Complex.exp (((t:ℝ):ℂ) * ∫ x, (Complex.exp (Complex.I * (((ξ*x:ℝ):ℂ))) - 1) ∂M) := hLK
  have hMu : M univ = Pi C := by simp [M,Measure.restrict_apply]
  have hFin : M univ < ⊤ := hMu ▸ hMass
  have hPos : 0 < M univ := by
    by_contra! h
    have hzero : M = 0 := Measure.measure_univ_eq_zero.mp (le_antisymm h bot_le)
    have hz : Q0.map (L 1) = Measure.dirac (0:ℝ) := by
      letI : IsProbabilityMeasure (Q0.map (L 1)) := Measure.isProbabilityMeasure_map (hLm 1)
      apply Measure.ext_of_charFun
      funext ξ
      rw [hLK']
      simp [hzero]
    have hAE : L 1 =ᵐ[Q0] (fun _ => 0) :=
      (show HasLaw (L 1) (Measure.dirac (0:ℝ)) Q0 from ⟨hLm 1,hz⟩).ae_eq_of_dirac
    have hs : (∫⁻ w, ENNReal.ofReal (L 1 w) ∂Q0) = 0 := by
      have he : (fun w => ENNReal.ofReal (L 1 w)) =ᵐ[Q0] (fun _ => 0) := by
        filter_upwards [hAE] with w hw
        simp [hw]
      rw [lintegral_congr_ae he]
      simp
    exact (by simp : (0:ENNReal) ≠ ⊤) (hs.symm.trans hLinf.1)
  let r : NNReal := (M univ).toNNReal
  have hrcoe : (r:ENNReal) = M univ := ENNReal.coe_toNNReal hFin.ne
  have hr : 0<r := ENNReal.toNNReal_pos hPos.ne' hFin.ne
  let F : Measure ℝ := (r:ENNReal)⁻¹ • M
  letI : IsProbabilityMeasure F := ⟨by
    simp [F,Measure.smul_apply,← hrcoe,ENNReal.inv_mul_cancel,ne_of_gt hr]⟩
  have hScale : M = (r:ENNReal) • F := by
    change M = (r:ENNReal) • ((r:ENNReal)⁻¹ • M)
    rw [smul_smul,ENNReal.mul_inv_cancel (by simpa using ne_of_gt hr) (by simp),one_smul]
  have hM0 : M {0} = 0 := le_antisymm ((Measure.restrict_le_self (s := C) (μ := Pi) {0}).trans hTriplet.1.le) bot_le
  have hF0 : F {0} = 0 := by simp [F,Measure.smul_apply,hM0]
  obtain ⟨B,mB,Q1,τ,W,p1,hdF⟩ := levy_foundations_compoundPoissonDriverExists r hr F
  letI : MeasurableSpace B := mB
  letI : IsProbabilityMeasure Q1 := p1
  have hd : IsCompoundPoissonDriver τ W r F Q1 :=
    ⟨hdF.measurable_interarrival,hdF.measurable_mark,hdF.indep,hdF.law_interarrival,hdF.law_mark⟩
  let Z : NNReal → B → ℝ := fun t w => compoundPoisson 0 τ W (t:ℝ) w
  have hZ : Kyprianou.Ch06.IsRealLevyProcess Q1 Z :=
    Kyprianou.Ch06.WorkerA.compoundPoissonDriverIsRealLevyProcess Q1 r F τ W hr hdF
  have hmarg : ∀ t, Q0.map (L t) = Q1.map (Z t) :=
    sameLargeJumpCharGivesCompoundPoissonMarginalV3 Q0 Q1 L hLm τ W r hr F M hF0 hd hScale hZ.1 hLK'
  have hpath := (realNativeMarginalsDetermineWholeLawV3 Q1 Q0 Z L hZ hLl (fun t => (hmarg t).symm)).symm
  have hInt (f : ℝ → ENNReal) (hf : Measurable f) :
      (∫⁻ w, f (L 1 w) ∂Q0) = ∫⁻ w, f (Z 1 w) ∂Q1 := by
    rw [← lintegral_map' hf.aemeasurable (hLm 1),hmarg,lintegral_map hf (hZ.1 1)]
  have hFU := undefinedCompoundPoissonTimeOneRequiresUndefinedMarksV3 Q1 τ W r hr F hd
    ((hInt _ ENNReal.measurable_ofReal).symm.trans hLinf.1)
    ((hInt _ (ENNReal.measurable_ofReal.comp measurable_neg)).symm.trans hLinf.2)
  let W' (n : ℕ) (z : A × B) := W n z.2
  let τ' (n : ℕ) (z : A × B) := τ n z.2
  let Y (t : NNReal) (z : A × B) := Z t z.2 + R t z.1
  have hd' : IsCompoundPoissonDriver τ' W' r F (Q0.prod Q1) :=
    compoundPoissonDriverLiftRightV3 Q0 Q1 τ W r F hd
  have hW (n : Nat) : (Q0.prod Q1).map (W' n) = F := (hd'.law_mark n).map_eq
  have hI' : iIndepFun W' (Q0.prod Q1) := iIndepFun.precomp Sum.inr_injective hd'.indep
  have hYrc : ∀ᵐ z ∂Q0.prod Q1, ∀ t, ContinuousWithinAt (fun s => Y s z) (Ici t) t := by
    have hzr := hZ.2.2.2.2.mono fun w hw t => (hw t).1
    have h1 := (Measure.quasiMeasurePreserving_fst (μ:=Q0) (ν:=Q1)).tendsto_ae.eventually hRrc
    have h2 := (Measure.quasiMeasurePreserving_snd (μ:=Q0) (ν:=Q1)).tendsto_ae.eventually hzr
    filter_upwards [h1,h2] with z hr' hz' t
    exact (hz' t).add (hr' t)
  refine ⟨A × B,inferInstance,Q0.prod Q1,inferInstance,Y,W',hX.1,
    fun t => ((hZ.1 t).comp measurable_snd).add ((hRm t).comp measurable_fst),
    hX.2.2.2.2.mono (fun w hw t => (hw t).1),hYrc,
    hOrig.trans (independentLargePathReplacementUnderAEMeasurableOriginalV3 Q0 Q1 R L Z hRm hLpath hZ.1 hI hpath),
    hd'.measurable_mark,hI',fun n => (hW n).trans (hW 0).symm,?_,?_,?_⟩
  · rw [hW]
    change (r:ENNReal)⁻¹ • M = _
    rw [hrcoe]
  · rwa [hW]
  · exact compoundPoissonDriverNormalizedClockV2 (Q0.prod Q1) τ' W' r F hd' hr
      (fun t (z : A × B) => R t z.1)
      ((Measure.quasiMeasurePreserving_fst (μ:=Q0) (ν:=Q1)).tendsto_ae.eventually hRb)
