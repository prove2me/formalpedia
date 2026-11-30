-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.actualJointTerminalMeshConvergenceV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T04:58:09.581407+00:00
-- url     : https://prove2.me/submissions/2fe2fa8b-f70b-40fc-a36c-09df51b6baf7

import Theorems.hex_a6.hex_4e.Thm_Kyprianou_Ch06_Bridges_terminalLiveInverseMeshEpochLimitV2
import Theorems.hex_d7.hex_84.Thm_Kyprianou_Ch06_Bridges_measurableUniversalCompletedMaximumPairV2
import Theorems.hex_fc.hex_32.Thm_Kyprianou_Ch06_Bridges_fixedLevelAtomlessnessUniqueCompletedExtremaV2
import Theorems.hex_41.hex_59.Thm_Kyprianou_Ch06_Bridges_independentExponentialProductLevyObservationV2
import Theorems.hex_55.hex_6c.Thm_Kyprianou_Ch06_Bridges_canonicalUniqueCompletedEpochContactV2
import Theorems.hex_21.hex_97.Thm_Kyprianou_Ch06_Bridges_realLevyIndependentClockLeftContinuousV2
import Theorems.hex_59.hex_00.Thm_Kyprianou_Ch06_independentExponentialClockCoordinateLaw
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Theorems.hex_0e.hex_90.Thm_Kyprianou_Ch06_finiteHorizonInverseMeshPathLimit
import Theorems.hex_8b.hex_cb.Thm_Kyprianou_Ch06_exponentialProductSurvivalWeightedReward
import Theorems.hex_83.hex_b8.Thm_Kyprianou_Ch06_antitoneProductExponentialHorizonLeftContinuous
import Theorems.hex_e1.hex_ed.Thm_Kyprianou_Ch06_independentExponentialClockSupremumRewardTransport
import Theorems.hex_4e.hex_ab.Thm_Kyprianou_Ch06_terminalSingleCellMeshIntegralLimit
import Theorems.hex_31.hex_dd.Thm_Kyprianou_Ch06_inverseClockApproximatesStrictRecordBeforeHorizon
import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Kyprianou.Ch06 ProbabilityTheory
/-- A mesh with one live reward per path admits termwise integration and dominated convergence. -/
private theorem complexCell {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : ℝ → ℕ → Ω → Complex)
    (f : Ω → Complex)
    (hA : ∀ h : ℝ, 0 < h → ∀ n : ℕ, AEStronglyMeasurable (A h n) P)
    (hcell : ∀ h : ℝ, 0 < h → ∀ᵐ w ∂P, ∃ n : ℕ,
      ‖A h n w‖ ≤ 1 ∧ ∀ k ≠ n, A h k w = 0)
    (hlim : ∀ᵐ w ∂P, Tendsto (fun h : ℝ => ∑' n : ℕ, A h n w)
      (nhdsWithin 0 (Ioi 0)) (nhds (f w))) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, ∫ w, A h n w ∂P)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ w, f w ∂P)) := by
  have heq (h : ℝ) (hh : 0 < h) :
      (∫ w, ∑' n : ℕ, A h n w ∂P) = ∑' n : ℕ, ∫ w, A h n w ∂P := by
    apply integral_tsum (hA h hh)
    rw [← lintegral_tsum (fun n => (hA h hh n).enorm)]
    have hle : (∫⁻ w, ∑' n : ℕ, ‖A h n w‖ₑ ∂P) ≤ ∫⁻ _ : Ω, (1:ENNReal) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hcell h hh] with w hw
      obtain ⟨n,hn,hzero⟩ := hw
      rw [tsum_eq_single n]
      · simpa only [← ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hn
      · intro k hk
        rw [hzero k hk]
        simp
    have hfin : (∫⁻ _ : Ω, (1:ENNReal) ∂P) < ⊤ := by simp
    exact (hle.trans_lt hfin).ne
  have hD := tendsto_integral_filter_of_dominated_convergence
    (F := fun h w => ∑' n : ℕ, A h n w) (f := f) (μ := P) (fun _ => 1)
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      exact AEStronglyMeasurable.tsum (hA h hh))
    (by
      filter_upwards [self_mem_nhdsWithin] with h hh
      filter_upwards [hcell h hh] with w hw
      obtain ⟨n,hn,hzero⟩ := hw
      rw [tsum_eq_single n hzero]
      exact hn)
    (integrable_const 1) hlim
  apply (tendsto_congr' _).mp hD
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact heq h hh

/-- Integrate a bounded reward on survival of an independent exponential horizon. -/
private theorem complexSurvival {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (T : Omega → WithTop NNReal) (W : Omega → Complex)
    (hT : AEMeasurable T P) (hW : AEMeasurable W P)
    (hB : ∀ᵐ w ∂P, ‖W w‖ ≤ 1)
    (p : ℝ) (hp : 0 < p) :
    (∫ z : Omega × ℝ, if T z.1 < (z.2.toNNReal:WithTop NNReal)
      then W z.1 else 0 ∂P.prod (expMeasure p)) =
      ∫ w, if T w = ⊤ then 0 else (Real.exp (-p*(((T w).untopD (0:NNReal):NNReal):ℝ)):Complex)*W w ∂P := by
  let Q := expMeasure p
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  let f (z : Omega × ℝ) := if T z.1 < (z.2.toNNReal:WithTop NNReal) then W z.1 else 0
  let g (z : Omega × ℝ) := if hT.mk T z.1 < (z.2.toNNReal:WithTop NNReal) then hW.mk W z.1 else 0
  have hg : Measurable g := by
    apply Measurable.ite
    · exact measurableSet_lt (hT.measurable_mk.comp measurable_fst)
        (Measurable.withTop_coe (continuous_real_toNNReal.measurable.comp measurable_snd))
    · exact hW.measurable_mk.comp measurable_fst
    · exact measurable_const
  have hfg : f =ᵐ[P.prod Q] g := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hT.ae_eq_mk,
      Measure.quasiMeasurePreserving_fst.tendsto_ae hW.ae_eq_mk] with z hz hw
    dsimp [f,g]
    rw [hz,hw]
  have hf : Integrable f (P.prod Q) := by
    apply (integrable_const (1:ℝ)).mono' (hg.aemeasurable.congr hfg.symm).aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hB] with z hz
    change ‖(if T z.1 < (z.2.toNNReal:WithTop NNReal) then W z.1 else 0)‖ ≤ 1
    by_cases h : T z.1 < (z.2.toNNReal:WithTop NNReal)
    · rw [if_pos h]; exact hz
    · rw [if_neg h]; norm_num
  change (∫ z, f z ∂P.prod Q) = _
  rw [integral_prod f hf]
  apply integral_congr_ae
  filter_upwards with w
  by_cases ht : T w = ⊤
  · rw [if_pos ht]
    have he : (fun y : ℝ => f (w,y)) = fun _ => (0:Complex) := by
      funext y
      change (if T w < (y.toNNReal:WithTop NNReal) then W w else 0) = 0
      rw [ht,if_neg (not_lt_of_ge le_top)]
    rw [he,integral_zero]
  · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
    have he : (fun y : ℝ => f (w,y)) = (Ioi (u:ℝ)).indicator (fun _ => W w) := by
      funext y
      have hlt : T w < (y.toNNReal:WithTop NNReal) ↔ (u:ℝ) < y := by
        rw [← hu,WithTop.coe_lt_coe]
        by_cases hy : 0 ≤ y
        · exact (NNReal.coe_lt_coe.symm.trans (by rw [Real.coe_toNNReal _ hy]))
        · have hy' : y.toNNReal = 0 := Real.toNNReal_of_nonpos (le_of_not_ge hy)
          rw [hy']
          exact iff_of_false (not_lt_of_ge zero_le) (not_lt_of_ge (le_trans (le_of_not_ge hy) u.coe_nonneg))
      simp only [f,hlt,indicator,mem_Ioi]
    rw [he,integral_indicator measurableSet_Ioi,integral_const]
    rw [if_neg ht,← hu,WithTop.untopD_coe]
    rw [Complex.real_smul]
    change ((Q.restrict (Ioi (u:ℝ)) univ).toReal:Complex) * W w = _
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rw [AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real p (u:ℝ) hp u.coe_nonneg,
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
    ring


theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p : Real) (alpha beta : Complex) (hp : 0 < p)
    (ha : 0 ≤ alpha.re) (hb : 0 ≤ beta.re)
    (hK0 : (∫ w, let tau := inverseLocalTime L 0 w
        if tau = ⊤ then (0:Real) else Real.exp (-p*((tau.untopD 0:NNReal):Real)) ∂P) = 1)
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | X r.toNNReal w = x} = 0)
    (e : Omega → NNReal) (he : Measurable e)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t:ℝ))))
    (hInd : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set ℝ) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    Tendsto (fun h : ℝ => ∑' n : ℕ, (
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        if tau = ⊤ then (0:Complex) else Complex.exp (-((p:Complex)+alpha)*↑((tau.untopD 0:NNReal):ℝ) -
          beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) -
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tauNext.untopD 0:NNReal):ℝ) -
          alpha*↑((tau.untopD 0:NNReal):ℝ) - beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ w, Complex.exp (-alpha*↑((sSup {r : NNReal | r ≤ e w ∧
        ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ e w ∧
          |(u:Real)-(r:Real)| < eps ∧ runningMaximum X (e w) w-eps < X u w}:NNReal):Real)
        -beta*↑(runningMaximum X (e w) w)) ∂P)) := by
  classical
  let Q := expMeasure p
  letI : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure hp
  let N := P.prod Q
  let T (s : NNReal) (w : Omega) := inverseLocalTime L s w
  let R (t : NNReal) (w : Omega) := Real.exp (-runningMaximum X t w)
  let W (s : NNReal) (w : Omega) := Complex.exp
    (-alpha*↑(((T s w).untopD 0:NNReal):Real)-beta*↑(runningMaximum X ((T s w).untopD 0) w))
  let U (h : ℝ) (n : ℕ) (z : Omega × ℝ) :=
    if T (h.toNNReal*(n:NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal)
    then W (h.toNNReal*(n:NNReal)) z.1 else 0
  let V (h : ℝ) (n : ℕ) (z : Omega × ℝ) :=
    if T (h.toNNReal*((n+1:ℕ):NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal)
    then W (h.toNNReal*(n:NNReal)) z.1 else 0
  let A (h : ℝ) (n : ℕ) (z : Omega × ℝ) := U h n z - V h n z
  let G (t : NNReal) (w : Omega) := sSup {r : NNReal | r ≤ t ∧
      ∀ eps : Real, 0 < eps → ∃ u : NNReal, u ≤ t ∧
        |(u:Real)-(r:Real)| < eps ∧ runningMaximum X t w-eps < X u w}
  let f (z : Omega × ℝ) := Complex.exp
    (-alpha*↑((G z.2.toNNReal z.1):Real)-beta*↑(runningMaximum X z.2.toNNReal z.1))
  have hmono : ∀ᵐ w ∂P, Monotone (fun t => L t w) :=
    hL.2.2.2.1.mono (fun _ hw => hw.2.1)
  have hLm (t : NNReal) : Measurable (L t) :=
    (hL.2.2.1 t).mono (hL.1.2 t) le_rfl
  have hTm (s : NNReal) : AEMeasurable (T s) P := by
    exact Bridges.randomLevelInverseClockAEMeasurableV2 P L (fun _ => s) hLm aemeasurable_const hmono
  have hWm (s : NNReal) : AEMeasurable (W s) P := by
    have ht : AEMeasurable (fun w => (T s w).untopD 0) P := by
      apply (((hTm s).measurable_mk.untopD 0).aemeasurable).congr
      filter_upwards [(hTm s).ae_eq_mk] with w hw
      rw [hw]
    have hm := Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX
      (fun w => (T s w).untopD 0) ht
    exact ((aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (measurable_coe_nnreal_real.comp_aemeasurable ht))).sub
      (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable hm))).cexp
  have hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      (∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) := by
    filter_upwards [Bridges.genericCadlag P X hX.2.2.2.2,hX.2.2.2.2,hX.2.1] with w hc hr hz
    exact ⟨hz,fun t => (hr t).1,fun t => by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hc 1 t⟩
  have hRprops : ∀ᵐ w ∂P, Antitone (fun t => R t w) ∧
      ∀ t, 0 ≤ R t w ∧ R t w ≤ 1 := by
    filter_upwards [hpath] with w hw
    obtain ⟨hz,hr,hbd⟩ := hw
    have hn (t : NNReal) : 0 ≤ runningMaximum X t w := by
      rw [runningMaximum,← hz]
      exact le_csSup (hbd t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    refine ⟨?_,fun t => ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (by linarith [hn t])⟩⟩
    intro t u htu
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact csSup_le_csSup (hbd u) ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
      (image_mono (Icc_subset_Icc_right htu))
  have h0 : ∀ᵐ w ∂P, T 0 w = 0 := by
    let g (w : Omega) := if T 0 w = ⊤ then (0:ℝ) else
      Real.exp (-p*(((T 0 w).untopD (0:NNReal):NNReal):ℝ))
    have hg : (∫ w, g w ∂P) = 1 := by simpa [g,T] using hK0
    have hi : Integrable g P := by
      by_contra hn
      rw [integral_undef hn] at hg
      norm_num at hg
    have hb' : ∀ᵐ w ∂P, 0 ≤ 1-g w := by
      filter_upwards with w
      dsimp [g]
      split_ifs
      · norm_num
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (NNReal.coe_nonneg _)))
    have hInt : (∫ w, 1-g w ∂P) = 0 := by
      rw [integral_sub (integrable_const 1) hi,integral_const,hg]
      simp
    have hz := (integral_eq_zero_iff_of_nonneg_ae hb' ((integrable_const 1).sub hi)).mp hInt
    filter_upwards [hz] with w hw
    change 1-g w = 0 at hw
    have he : g w = 1 := by linarith
    by_cases ht : T 0 w = ⊤
    · simp [g,ht] at he
    · obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [show g w = Real.exp (-p*(u:ℝ)) from by
        dsimp only [g]
        rw [if_neg ht,← hu,WithTop.untopD_coe]] at he
      have hu0 : u = 0 := by
        rw [← Real.exp_zero] at he
        have hh := Real.exp_injective he
        have hc : (u:ℝ) = 0 := by nlinarith [NNReal.coe_nonneg u]
        exact NNReal.coe_injective (by simpa using hc)
      rw [← hu,hu0]
      rfl
  obtain ⟨M,hM,hMeq⟩ := canonicalPathMeasurablePrefixSupremum
  let C (z : Omega × NNReal) := Real.exp (-(M (z.2,fun t => X t z.1)).toReal)
  have hpm : Measurable (fun w t => X t w) := measurable_pi_lambda _ hX.1
  have hC : Measurable C := by
    have hm : Measurable (fun z : Omega × NNReal =>
      (M (z.2,fun t => X t z.1)).toReal) :=
      hM.ennreal_toReal.comp (measurable_snd.prodMk (hpm.comp measurable_fst))
    exact hm.neg.exp
  have hCeq : ∀ᵐ w ∂P, ∀ t, C (w,t) = R t w := by
    filter_upwards [hpath] with w hw
    obtain ⟨hz,hr,hbd⟩ := hw
    intro t
    have hn : 0 ≤ runningMaximum X t w := by
      rw [runningMaximum,← hz]
      exact le_csSup (hbd t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    dsimp [C,R]
    rw [hMeq _ hz hr hbd]
    change Real.exp (-(ENNReal.ofReal (runningMaximum X t w)).toReal) = _
    rw [ENNReal.toReal_ofReal hn]
  have hCAnti : ∀ᵐ w ∂P, Antitone (fun t => C (w,t)) := by
    filter_upwards [hCeq,hRprops] with w he hr
    intro a b hab
    change C (w,b) ≤ C (w,a)
    rw [he,he]
    exact hr.1 hab
  have hCleft := antitoneProductExponentialHorizonLeftContinuous P C hC hCAnti p hp
  have hleft : ∀ᵐ z ∂N, 0 < z.2.toNNReal ∧
      ContinuousWithinAt (fun t => R t z.1) (Iio z.2.toNNReal) z.2.toNNReal := by
    filter_upwards [hCleft,Measure.quasiMeasurePreserving_fst.tendsto_ae hCeq] with z hz he
    refine ⟨hz.1,?_⟩
    have hEq : (fun t => R t z.1) = (fun t => C (z.1,t)) := funext (fun t => (he t).symm)
    rw [hEq]
    exact hz.2
  have hTmono (w : Omega) : Monotone (fun s => T s w) := by
    intro a b hab
    unfold T inverseLocalTime
    exact sInf_le_sInf (image_mono fun t ht => hab.trans_lt ht)
  have hAeq (h : ℝ) (n : ℕ) (z : Omega × ℝ) :
      A h n z = if T (h.toNNReal*(n:NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal) ∧
        ¬ T (h.toNNReal*((n+1:ℕ):NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal)
      then W (h.toNNReal*(n:NNReal)) z.1 else 0 := by
    have hle : h.toNNReal*(n:NNReal) ≤ h.toNNReal*((n+1:ℕ):NNReal) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) (show 0 ≤ h.toNNReal from zero_le)
    let x := T (h.toNNReal*(n:NNReal)) z.1
    let y := T (h.toNNReal*((n+1:ℕ):NNReal)) z.1
    let t := (z.2.toNNReal:WithTop NNReal)
    let v := W (h.toNNReal*(n:NNReal)) z.1
    change (if x < t then v else 0) - (if y < t then v else 0) =
      if x < t ∧ ¬ y < t then v else 0
    have hxy : x ≤ y := hTmono z.1 hle
    by_cases hx : x < t
    · by_cases hy : y < t
      · rw [if_pos hx,if_pos hy,if_neg (fun h => h.2 hy),sub_self]
      · rw [if_pos hx,if_neg hy,if_pos ⟨hx,hy⟩,sub_zero]
    · have hy : ¬ y < t := fun h => hx (hxy.trans_lt h)
      rw [if_neg hx,if_neg hy,if_neg (fun h => hx h.1),sub_zero]
  have hWb (s : NNReal) : ∀ᵐ w ∂P, ‖W s w‖ ≤ 1 := by
    filter_upwards [hpath] with w hw
    have hn : 0 ≤ runningMaximum X ((T s w).untopD 0) w := by
      rw [runningMaximum,← hw.1]
      exact le_csSup (hw.2.2 _) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    rw [show ‖W s w‖ = _ from Complex.norm_exp _]
    apply Real.exp_le_one_iff.mpr
    simp [W,Complex.sub_re,Complex.mul_re]
    linarith [mul_nonneg ha (NNReal.coe_nonneg ((T s w).untopD 0)),mul_nonneg hb hn]
  let Y : NNReal → Omega × Real → Real := fun t z => X t z.1
  let E : Omega × Real → NNReal := fun z => z.2.toNNReal
  obtain ⟨hY,hE,hAtomY,hExpY,hIndY⟩ :=
    Bridges.independentExponentialProductLevyObservationV2 P X hX p hp hAtom
  have hu := Bridges.fixedLevelAtomlessnessUniqueCompletedExtremaV2 N Y E p hp hY hAtomY hE hExpY hIndY
  have hleftY := Bridges.realLevyIndependentClockLeftContinuousV2 N Y hY E hE (hleft.mono (fun _ hz => hz.1)) hIndY
  have hEpoch : ∀ᵐ z ∂N, lastEpochAtRunningMaximum X z.2.toNNReal z.1 = G z.2.toNNReal z.1 := by
    filter_upwards [hu,hleftY,hleft,Measure.quasiMeasurePreserving_fst.tendsto_ae hpath] with z hz hl ht hpathz
    exact (Bridges.canonicalUniqueCompletedEpochContactV2 X z.1 z.2.toNNReal ht.1
      hpathz.2.1 hl hpathz.2.2 hz.1).2.2
  have hGood : ∀ᵐ z ∂N, (∀ h : ℝ, 0 < h → ∃ n : ℕ,
      ‖A h n z‖ ≤ 1 ∧ ∀ k ≠ n, A h k z = 0) ∧
      Tendsto (fun h : ℝ => ∑' n : ℕ, A h n z)
        (nhdsWithin 0 (Ioi 0)) (nhds (f z)) := by
    filter_upwards [hleft,Measure.quasiMeasurePreserving_fst.tendsto_ae h0,
      Measure.quasiMeasurePreserving_fst.tendsto_ae hL.2.2.2.1,
      Measure.quasiMeasurePreserving_fst.tendsto_ae hRprops,
      Measure.quasiMeasurePreserving_fst.tendsto_ae hpath,
      Measure.quasiMeasurePreserving_fst.tendsto_ae
        (inverseClockApproximatesStrictRecordBeforeHorizon P X hX L F hL),hEpoch] with z hl hz hm hr hpathz hc hEpochz
    have hh := finiteHorizonInverseMeshPathLimit X L z.1 z.2.toNNReal 1 (by norm_num) hl.1 hz hm.2.1 (by simpa [R] using hr) (by simpa [R] using hl.2) hc
    have ht := Bridges.terminalLiveInverseMeshEpochLimitV2 X L z.1 z.2.toNNReal hl.1 hz hm.2.1 hm.2.2
    let live (h : Real) (n : Nat) := T (h.toNNReal*(n:NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal) ∧
      ¬ T (h.toNNReal*((n+1:Nat):NNReal)) z.1 < (z.2.toNNReal:WithTop NNReal)
    have hcell (h : Real) (hp' : 0 < h) : ∃ n : Nat, live h n ∧ ∀ k ≠ n, ¬ live h k := by
      obtain ⟨n,hn,hn',hother⟩ := hh.1 h hp'
      exact ⟨n,⟨hn,hn'⟩,hother⟩
    let n (h : Real) := if hp' : 0 < h then (hcell h hp').choose else 0
    have hn (h : Real) (hp' : 0 < h) : live h (n h) ∧ ∀ k ≠ n h, ¬ live h k := by
      simpa [n,hp'] using (hcell h hp').choose_spec
    let s (h : Real) := h.toNNReal*(n h:NNReal)
    let tau (h : Real) : Real := (((T (s h) z.1).untopD 0):NNReal)
    let H (h : Real) := runningMaximum X ((T (s h) z.1).untopD 0) z.1
    have ht' : Tendsto (fun h => (z.2.toNNReal:Real)-tau h)
        (nhdsWithin 0 (Ioi 0)) (nhds ((z.2.toNNReal:Real)-(G z.2.toNNReal z.1:Real))) := by
      rw [hEpochz] at ht
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with h hp'
      rw [tsum_eq_single (n h)]
      · exact if_pos (hn h hp').1
      · intro k hk
        exact if_neg ((hn h hp').2 k hk)
    have hTau : Tendsto tau (nhdsWithin 0 (Ioi 0)) (nhds (G z.2.toNNReal z.1:Real)) := by
      have hconst : Tendsto (fun _ : Real => (z.2.toNNReal:Real)) (nhdsWithin 0 (Ioi 0)) (nhds (z.2.toNNReal:Real)) := tendsto_const_nhds
      simpa only [sub_sub_cancel] using hconst.sub ht'
    have hH' : Tendsto (fun h => Real.exp (-H h))
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp (-runningMaximum X z.2.toNNReal z.1))) := by
      have hh' := hh.2
      simp only [neg_mul,one_mul] at hh'
      apply hh'.congr'
      filter_upwards [self_mem_nhdsWithin] with h hp'
      rw [tsum_eq_single (n h)]
      · rw [if_pos (hn h hp').1]
      · intro k hk
        exact if_neg ((hn h hp').2 k hk)
    have hH : Tendsto H (nhdsWithin 0 (Ioi 0)) (nhds (runningMaximum X z.2.toNNReal z.1)) := by
      have hlog := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hH'
      simpa [Function.comp_def,Real.log_exp] using hlog.neg
    constructor
    · intro h hp'
      refine ⟨n h,?_,?_⟩
      · rw [hAeq,if_pos (hn h hp').1]
        have hnon : 0 ≤ H h := by
          dsimp only [H]
          rw [runningMaximum,← hpathz.1]
          exact le_csSup (hpathz.2.2 _) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
        rw [show ‖W (s h) z.1‖ = _ from Complex.norm_exp _]
        apply Real.exp_le_one_iff.mpr
        simp [W,Complex.sub_re,Complex.mul_re]
        linarith [mul_nonneg ha (NNReal.coe_nonneg ((T (s h) z.1).untopD 0)),mul_nonneg hb hnon]
      · intro k hk
        rw [hAeq,if_neg ((hn h hp').2 k hk)]
    · have he : Tendsto (fun h => Complex.exp (-alpha*↑(tau h)-beta*↑(H h)))
          (nhdsWithin 0 (Ioi 0)) (nhds (f z)) := by
        exact Complex.continuous_exp.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hTau)).sub
            (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hH)))
      apply he.congr'
      filter_upwards [self_mem_nhdsWithin] with h hp'
      rw [tsum_eq_single (n h)]
      · rw [hAeq,if_pos (hn h hp').1]
      · intro k hk
        rw [hAeq,if_neg ((hn h hp').2 k hk)]
  have hprod (s r : NNReal) : Integrable (fun z : Omega × ℝ =>
      if T r z.1 < (z.2.toNNReal:WithTop NNReal) then W s z.1 else 0) N := by
    let TM := (hTm r).mk (T r)
    let WM := (hWm s).mk (W s)
    have hmeas : Measurable (fun z : Omega × ℝ =>
        if TM z.1 < (z.2.toNNReal:WithTop NNReal) then WM z.1 else 0) := by
      apply Measurable.ite
      · exact measurableSet_lt ((hTm r).measurable_mk.comp measurable_fst)
          (Measurable.withTop_coe (continuous_real_toNNReal.measurable.comp measurable_snd))
      · exact (hWm s).measurable_mk.comp measurable_fst
      · exact measurable_const
    apply (integrable_const (1:ℝ)).mono' (hmeas.aemeasurable.congr ?_).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (hWb s)] with z hz
      change ‖(if T r z.1 < (z.2.toNNReal:WithTop NNReal) then W s z.1 else 0)‖ ≤ 1
      by_cases h : T r z.1 < (z.2.toNNReal:WithTop NNReal)
      · rw [if_pos h]; exact hz
      · rw [if_neg h]; norm_num
    · filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae (hTm r).ae_eq_mk,
        Measure.quasiMeasurePreserving_fst.tendsto_ae (hWm s).ae_eq_mk] with z ht hw
      change (if TM z.1 < (z.2.toNNReal:WithTop NNReal) then WM z.1 else 0) =
        (if T r z.1 < (z.2.toNNReal:WithTop NNReal) then W s z.1 else 0)
      rw [show TM z.1 = T r z.1 from ht.symm,show WM z.1 = W s z.1 from hw.symm]
  have hAm (h : ℝ) (hh : 0 < h) (n : ℕ) : AEStronglyMeasurable (A h n) N :=
    ((hprod _ _).sub (hprod _ _)).aestronglyMeasurable
  have hlim := complexCell N A f hAm
    (fun h hh => hGood.mono (fun _ hw => hw.1 h hh)) (hGood.mono (fun _ hw => hw.2))
  obtain ⟨J,hJ,hJprop⟩ := Bridges.measurableUniversalCompletedMaximumPairV2
  let B (q : NNReal × (NNReal → Real)) := Complex.exp
    (-alpha*↑((J q).1:Real)-beta*↑(J q).2)
  have hB : Measurable B := by
    apply Measurable.cexp
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (measurable_coe_nnreal_real.comp hJ.fst))).sub
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hJ.snd))
  have hJlaw := independentExponentialClockCoordinateLaw P X hX.1 p hp e he
    (fun t => by rw [hExp t,ENNReal.toReal_ofReal (Real.exp_pos _).le]) hInd
  have hBE : (∫ z, f z ∂N) = ∫ w, Complex.exp
      (-alpha*↑((G (e w) w):Real)-beta*↑(runningMaximum X (e w) w)) ∂P := by
    calc
      _ = ∫ z, B (z.2.toNNReal,fun t => X t z.1) ∂N := by
        apply integral_congr_ae
        filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hpath] with z hz
        dsimp only [B,f]
        rw [show J (z.2.toNNReal,fun t => X t z.1) = (G z.2.toNNReal z.1,runningMaximum X z.2.toNNReal z.1) from hJprop _ hz.1 hz.2.1 hz.2.2 _]
      _ = ∫ q, B q ∂(N.map (fun z => (z.2.toNNReal,fun t => X t z.1))) := by
        exact (integral_map (show AEMeasurable (fun z : Omega × Real => (z.2.toNNReal,fun t => X t z.1)) N from (measurable_snd.real_toNNReal.prodMk (hpm.comp measurable_fst)).aemeasurable) hB.aestronglyMeasurable).symm
      _ = ∫ q, B q ∂(P.map (fun w => (e w,fun t => X t w))) := by rw [hJlaw]
      _ = _ := by
        rw [integral_map (he.prodMk hpm).aemeasurable hB.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [hpath] with w hw
        dsimp only [B]
        rw [show J (e w,fun t => X t w) = (G (e w) w,runningMaximum X (e w) w) from hJprop _ hw.1 hw.2.1 hw.2.2 _]
  rw [hBE] at hlim
  apply (tendsto_congr' _).mp hlim
  filter_upwards [self_mem_nhdsWithin] with h hh
  apply tsum_congr
  intro n
  rw [show (∫ z, A h n z ∂N) = (∫ z, U h n z ∂N) - ∫ z, V h n z ∂N from
      integral_sub (hprod _ _) (hprod _ _)]
  have hU := complexSurvival P
    (T (h.toNNReal*(n:NNReal))) (W (h.toNNReal*(n:NNReal))) (hTm _) (hWm _) (hWb _) p hp
  have hV := complexSurvival P
    (T (h.toNNReal*((n+1:ℕ):NNReal))) (W (h.toNNReal*(n:NNReal))) (hTm _) (hWm _) (hWb _) p hp
  change (∫ z, U h n z ∂N) = _ at hU
  change (∫ z, V h n z ∂N) = _ at hV
  rw [hU,hV]
  congr 1
  all_goals
    apply integral_congr_ae
    filter_upwards with w
    dsimp [T,W,R]
    split_ifs <;> try rfl
    all_goals rw [Complex.ofReal_exp,← Complex.exp_add]; push_cast; congr 1; ring
