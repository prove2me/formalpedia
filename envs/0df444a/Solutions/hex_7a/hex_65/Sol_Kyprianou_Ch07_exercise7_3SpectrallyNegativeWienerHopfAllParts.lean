-- Prove2me | solution 1 for Kyprianou.Ch07.exercise7_3SpectrallyNegativeWienerHopfAllParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:17:22.137148+00:00
-- url     : https://prove2.me/submissions/2fffc9e8-28e1-4e73-b2fc-cc172260004c

import Theorems.hex_7f.hex_a0.Thm_Kyprianou_Ch07_allTimeInfimumLaplaceLimit
import Theorems.hex_5a.hex_50.Thm_Kyprianou_Ch07_clippedSecantInfimumFromExtendedDerivative
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_e8.hex_b2.Thm_Kyprianou_Ch04_runningInfimumExpRewardProperties
import Theorems.hex_b3.hex_ee.Thm_Kyprianou_Ch04_lowerBoundIffPositiveInfimumReward
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.WithTop
import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Theorems.hex_71.hex_ce.Thm_Kyprianou_Ch03_upwardPassageProbabilityAndDrift
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Theorems.hex_c6.hex_83.Thm_AvramDividend_Classical_avram_a06_finite_real_measures_eq_of_Ioi
import Theorems.hex_b9.hex_1d.Thm_Kyprianou_Ch06_gammaRealMomentGeneratingFunction
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Real
import Theorems.hex_b1.hex_9f.Thm_Kyprianou_Ch07_driftingOscillatingIntegralTrichotomy
import Theorems.hex_62.hex_99.Thm_markedClockCountableRightEvaluation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
open Classical
set_option autoImplicit false

private theorem snChapterSevenCompletedRepresentationV1
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (psi : ℝ → ℝ) (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hnegOpen : nu (Ioi (0 : ℝ)) = 0)
    (hLaplace : ∀ q : ℝ, 0 ≤ q →
      (∫ w, Real.exp (q * X 1 w) ∂P) = Real.exp (psi q)) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace (NullMeasurableSpace Omega P)),
    ∃ L : SpectrallyNegativeLevy P.completion F,
      (∀ᵐ w ∂P.completion, ∀ t, L.X t w = X t w) ∧
      (∀ q : ℝ, 0 ≤ q → L.ψ q = psi q) := by
  have hneg : nu (Ici (0 : ℝ)) = 0 := by
    rw [show Ici (0 : ℝ) = Ioi 0 ∪ {0} from by ext x; simp [le_iff_eq_or_lt,or_comm]]
    exact le_antisymm ((measure_union_le (Ioi 0) {0}).trans (by rw [hnegOpen,hTriplet.1,zero_add])) bot_le
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => X t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨fun t _ hs => ((hX.1 t) hs).nullMeasurableSet, hX.2.1, ?_, hX.2.2.2.1, hX.2.2.2.2⟩
    intro s t
    have hm (f : Omega → ℝ) (hf : Measurable f) :
        P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
      ext A hA
      have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
        fun _ hs => (hf hs).nullMeasurableSet
      rw [Measure.map_apply hfc hA, Measure.map_apply hf hA]
      rfl
    change P.completion.map (fun w : NullMeasurableSpace Omega P => X (s+t) w - X s w) =
      P.completion.map (fun w : NullMeasurableSpace Omega P => X t w)
    exact (hm (fun w : Omega => X (s+t) w - X s w)
      ((hX.1 (s+t)).sub (hX.1 s))).trans
      ((hX.2.2.1 s t).trans (hm (X t) (hX.1 t)).symm)
  have hYC : IsLevyKhintchineTriplet P.completion Y b sigma2 nu := by
    refine ⟨hTriplet.1, hTriplet.2.1, hTriplet.2.2.1, ?_⟩
    intro t theta
    have ht := hX.1 t
    have hm : Measurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ))) := by
      fun_prop
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable (fun w : Omega =>
        Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)))
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from
          hm.aestronglyMeasurable)
    rw [hmap] at hi
    change (∫ w : NullMeasurableSpace Omega P,
      Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P.completion) = _
    rw [← hi]
    exact hTriplet.2.2.2 t theta
  obtain ⟨F,L,hEq,hb,hSig,hNu⟩ :=
    Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
      P.completion Y b sigma2 nu hY hYC hneg
  refine ⟨F,L,hEq,?_⟩
  intro q hq
  have hm : Measurable (fun w : Omega => Real.exp (q * X 1 w)) :=
    (measurable_const.mul (hX.1 1)).exp
  have hi := integral_map hId.aemeasurable
    (show AEStronglyMeasurable (fun w : Omega => Real.exp (q * X 1 w))
      (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
        (fun w => w) P.completion) from by rw [hmap]; exact hm.aestronglyMeasurable)
  rw [hmap] at hi
  have hc : (∫ w, Real.exp (q * L.X 1 w) ∂P.completion) =
      ∫ w : Omega, Real.exp (q * X 1 w) ∂P := by
    rw [hi]
    apply integral_congr_ae
    filter_upwards [hEq] with w hw
    rw [hw 1]
  apply Real.exp_injective
  calc
    Real.exp (L.ψ q) = (∫ w, Real.exp (q * L.X 1 w) ∂P.completion) := by
      simpa [SpectrallyNegativeLevy.ψ] using (L.laplace 1 q hq).2.symm
    _ = _ := hc.trans (hLaplace q hq)


private theorem allTimeInfimumRewardMeasurableV1 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F) (beta : ℝ) (hb : 0 < beta) :
    Measurable (fun w => if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0) := by
  classical
  let _ : IsProbabilityMeasure P := L.isProbability
  let g : NNReal × Omega → ℝ := fun z =>
    Real.exp (beta * sInf ((fun t : NNReal => L.X t z.2) '' Iic z.1))
  obtain ⟨hg,hg0,hg1,hga⟩ := Kyprianou.Ch04.runningInfimumExpRewardProperties P F L beta hb
  let a : ℕ → Omega → ℝ := fun n w => g (n,w)
  have hm (n : ℕ) : Measurable (a n) := hg.comp (measurable_const.prodMk measurable_id)
  have ha (w : Omega) : Antitone (fun n => a n w) := fun n k hnk =>
    hga w (by exact_mod_cast hnk)
  have he (w : Omega) : (⨅ n : ℕ, a n w) =
      if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0 := by
    let x : NNReal → ℝ := fun t => L.X t w
    have hbd (t : NNReal) : BddBelow (x '' Iic t) := by
      convert levy_path_bddBelow_finite_horizon L t w using 1
      ext y
      constructor <;> rintro ⟨s,hs,he⟩ <;> exact ⟨s,hs,he.symm⟩
    have hgb : BddBelow (range (fun n => a n w)) :=
      ⟨0,by rintro v ⟨n,rfl⟩; exact hg0 _⟩
    change (⨅ n, a n w) = if BddBelow (range x) then Real.exp (beta*sInf (range x)) else 0
    by_cases hx : BddBelow (range x)
    · rw [if_pos hx]
      have hlow : Real.exp (beta*sInf (range x)) ≤ ⨅ n, a n w := by
        apply le_ciInf
        intro n
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hb.le
        apply le_csInf (show (x '' Iic (n:NNReal)).Nonempty from ⟨x 0,0,by simp,rfl⟩)
        rintro y ⟨t,ht,rfl⟩
        exact csInf_le hx ⟨t,rfl⟩
      apply le_antisymm _ hlow
      have hpos : 0 < ⨅ n, a n w := (Real.exp_pos _).trans_le hlow
      have hlog : Real.log (⨅ n, a n w) / beta ≤ sInf (range x) := by
        apply le_csInf (range_nonempty x)
        rintro y ⟨t,rfl⟩
        obtain ⟨n,hn⟩ := exists_nat_ge t
        have h1 := ciInf_le hgb n
        have h2 : a n w ≤ Real.exp (beta*x t) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (csInf_le (hbd _) ⟨t,hn,rfl⟩) hb.le
        have hh := Real.log_le_log hpos (h1.trans h2)
        rw [Real.log_exp] at hh
        exact (div_le_iff₀ hb).2 (by simpa [mul_comm] using hh)
      have hh := Real.exp_le_exp.mpr ((div_le_iff₀ hb).mp hlog)
      rw [Real.exp_log hpos] at hh
      simpa [mul_comm] using hh
    · rw [if_neg hx]
      have hneg : ¬ 0 < ⨅ n, a n w := by
        intro hp
        exact hx ((Kyprianou.Ch04.lowerBoundIffPositiveInfimumReward x beta hb hbd).2 hp)
      exact le_antisymm (le_of_not_gt hneg) (le_ciInf fun n => hg0 _)
  have h := Measurable.iInf hm
  rw [show (fun w => if BddBelow (range (fun t : NNReal => L.X t w))
    then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0) =
    (fun w => ⨅ n, a n w) from funext fun w => (he w).symm]
  exact h

private theorem exercise73InfimumFactorAndMeasV1
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (psi : ℝ → ℝ) (drift : WithBot ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralNegative : Pi (Ioi 0) = 0)
    (hNotNegativeSubordinator : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w))
    (hLaplace : ∀ theta : ℝ, 0 ≤ theta →
      (∫ w, Real.exp (theta * X 1 w) ∂P) = Real.exp (psi theta))
    (hPsi0 : psi 0 = 0)
    (hDerivative : Tendsto
      (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift)) :
    let infFinite : Omega → Prop := fun w => ∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w
    let infimum : Omega → ℝ := fun w => sInf {x : ℝ | ∃ t : NNReal, x = X t w}
    ∀ beta : ℝ, 0 < beta →
     AEMeasurable (fun w => if infFinite w then Real.exp (beta * infimum w) else 0) P ∧
     ((drift < 0 →
        (∫ w, if infFinite w then Real.exp (beta * infimum w) else 0 ∂P) = 0) ∧
      (∀ d : ℝ, drift = (d : WithBot ℝ) → 0 ≤ d →
        (∫ w, if infFinite w then Real.exp (beta * infimum w) else 0 ∂P) =
          d * beta / psi beta)) := by
  classical
  dsimp only
  intro beta hb
  obtain ⟨F,L,hpath,hexp⟩ := snChapterSevenCompletedRepresentationV1
    P X b sigma2 Pi psi hX hTriplet hSpectralNegative hLaplace
  have hNot : ¬ ∀ᵐ w ∂P.completion, Antitone (fun t : NNReal => L.X t w) := by
    intro h
    apply hNotNegativeSubordinator
    filter_upwards [h,hpath] with w hL hE
    intro s t hst
    exact neg_le_neg (show X t w ≤ X s w from calc
      X t w = L.X t w := (hE t).symm
      _ ≤ L.X s w := hL hst
      _ = X s w := hE s)
  let g : NullMeasurableSpace Omega P → ℝ := fun w =>
    if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0
  let f : Omega → ℝ := fun w =>
    if (∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w)
      then Real.exp (beta * sInf {x : ℝ | ∃ t : NNReal, x = X t w}) else 0
  have hg : Measurable g := allTimeInfimumRewardMeasurableV1 P.completion F L beta hb
  have hEq : f =ᵐ[P] g := by
    filter_upwards [hpath] with w hw
    have hS : {x : ℝ | ∃ t : NNReal, x = X t w} =
        range (fun t : NNReal => L.X t w) := by
      ext x
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨t,hw t⟩
      · rintro ⟨t,rfl⟩
        exact ⟨t,hw t⟩
    have hB : (∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w) ↔
        BddBelow (range (fun t : NNReal => L.X t w)) := by
      constructor
      · rintro ⟨M,hM⟩
        refine ⟨-M,?_⟩
        rintro _ ⟨t,rfl⟩
        exact (hM t).trans_eq (hw t).symm
      · rintro ⟨M,hM⟩
        refine ⟨-M,?_⟩
        intro t
        simpa only [neg_neg,hw t] using hM ⟨t,rfl⟩
    simp only [f,g,hB,hS]
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hMeas : AEMeasurable f P := (show NullMeasurable (fun w : Omega => g w) P from hg).aemeasurable.congr hEq.symm
  have hI : (∫ w, f w ∂P) = ∫ w, g w ∂P.completion := by
    have hi := integral_map hId.aemeasurable
      (show AEStronglyMeasurable f
        (@Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
          (fun w => w) P.completion) from by rw [hmap]; exact hMeas.aestronglyMeasurable)
    rw [hmap] at hi
    exact hi.trans (integral_congr_ae hEq)
  have hSlope := Kyprianou.Ch07.allTimeInfimumLaplaceLimit P.completion F L hNot beta hb
  change (∫ w, g w ∂P.completion) = _ at hSlope
  have hp : EqOn L.ψ psi (Ici (0 : ℝ)) := hexp
  have hc : ConvexOn ℝ (Ici (0 : ℝ)) psi :=
    (levy_laplace_exponent_convexOn_nonnegative L).congr hp
  have hm : MonotoneOn (fun theta : ℝ => psi theta / theta) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    simpa only [hPsi0,sub_zero] using hc.secant_mono (show (0:ℝ) ∈ Ici (0:ℝ) from show (0:ℝ) ≤ 0 from le_rfl)
      hx'.le hy'.le hx'.ne' hy'.ne' hxy
  have hd : Tendsto (fun theta : ℝ => ((psi theta / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift) := by
    simpa only [hPsi0,sub_zero] using hDerivative
  have hs := Kyprianou.Ch07.clippedSecantInfimumFromExtendedDerivative psi drift hPsi0 hc hm hd
  have hSet : ((fun theta : ℝ => L.ψ theta / theta) '' Ioi 0) =
      ((fun theta : ℝ => psi theta / theta) '' Ioi 0) := by
    apply Set.image_congr
    intro t ht
    rw [hexp t (show 0 < t from ht).le]
  rw [hSet,hexp beta hb.le] at hSlope
  refine ⟨hMeas,?_⟩
  change ((drift < 0 → (∫ w, f w ∂P) = 0) ∧
      (∀ d : ℝ, drift = (d : WithBot ℝ) → 0 ≤ d →
        (∫ w, f w ∂P) = d * beta / psi beta))
  rw [hI,hSlope]
  exact ⟨fun h => by rw [hs.1 h,zero_mul,zero_div], fun d e h => by rw [hs.2 d e h]⟩

open MeasureTheory Filter Set ProbabilityTheory Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem extendedRightSlopeNonnegativeIffExponentV1
    (f : ℝ → ℝ) (d : WithBot ℝ) (h0 : f 0 = 0)
    (hmon : MonotoneOn (fun x : ℝ => f x / x) (Ioi 0))
    (hd : Tendsto (fun theta : ℝ => (((f theta - f 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) :
    0 ≤ d ↔ ∀ theta : ℝ, 0 ≤ theta → 0 ≤ f theta := by
  have ht : Tendsto (fun theta : ℝ => ((f theta / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d) := by simpa only [h0, sub_zero] using hd
  have hpos : ∀ᶠ theta : ℝ in nhdsWithin 0 (Ioi 0), 0 < theta := self_mem_nhdsWithin
  have hne : NeBot (nhdsWithin (0 : ℝ) (Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  constructor
  · intro h θ hθ
    rcases hθ.eq_or_lt with e | hp
    · simp [← e,h0]
    by_contra! hn
    have hb : ((f θ/θ : ℝ) : WithBot ℝ) < d :=
      lt_of_lt_of_le (WithBot.coe_lt_coe.mpr (div_neg_of_neg_of_pos hn hp)) h
    have hh : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), f θ/θ < f x/x := by
      filter_upwards [ht (eventually_gt_nhds hb)] with x hx
      exact WithBot.coe_lt_coe.mp hx
    have hLt : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x < θ :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)
    obtain ⟨x, hx, hxx, hxθ⟩ := (hpos.and (hh.and hLt)).exists
    exact (not_lt_of_ge (hmon hx hp hxθ.le)) hxx
  · intro h
    by_contra! hn
    have hh : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), f x/x < 0 := by
      filter_upwards [ht (eventually_lt_nhds hn)] with x hx
      exact WithBot.coe_lt_coe.mp hx
    obtain ⟨x,hx,hxx⟩ := (hpos.and hh).exists
    exact (not_lt_of_ge (div_nonneg (h x hx.le) hx.le)) hxx


private theorem exercise73StrictAllTimePassageV1
    {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (psi : ℝ → ℝ) (Phi0 : ℝ) (drift : WithBot ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralNegative : Pi (Ioi 0) = 0)
    (hNotNegativeSubordinator : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w))
    (hLaplace : ∀ theta : ℝ, 0 ≤ theta →
      (∫ w, Real.exp (theta * X 1 w) ∂P) = Real.exp (psi theta))
    (hPsi0 : psi 0 = 0)
    (hDerivative : Tendsto
      (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds drift))
    (hPhi : 0 ≤ Phi0 ∧ psi Phi0 = 0 ∧
       ∀ theta : ℝ, 0 ≤ theta → psi theta = 0 → theta ≤ Phi0) :
    (Phi0 = 0 ↔ 0 ≤ drift) ∧
    (0 ≤ drift → ∀ x : ℝ, 0 ≤ x → 0 ≤ psi x) ∧ ∀ x : ℝ, 0 ≤ x →
      (P {w | ∃ t : NNReal, x < X t w}).toReal = Real.exp (-Phi0 * x) := by
  classical
  obtain ⟨F,L,hpath,hexp⟩ := snChapterSevenCompletedRepresentationV1
    P X b sigma2 Pi psi hX hTriplet hSpectralNegative hLaplace
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hNot : ¬ ∀ᵐ w ∂P.completion, Antitone (fun t : NNReal => L.X t w) := by
    intro h
    apply hNotNegativeSubordinator
    filter_upwards [h,hpath] with w hL hE
    intro s t hst
    exact neg_le_neg (show X t w ≤ X s w from calc
      X t w = L.X t w := (hE t).symm
      _ ≤ L.X s w := hL hst
      _ = X s w := hE s)
  obtain ⟨phi,hphi,hroot,hmax,hTail,_,hSign,_⟩ :=
    Kyprianou.Ch03.upwardPassageProbabilityAndDrift P.completion F L hNot
  have heq : phi = Phi0 := by
    apply le_antisymm (hPhi.2.2 phi hphi ((hexp phi hphi).symm.trans hroot))
    exact hmax Phi0 hPhi.1 ((hexp Phi0 hPhi.1).trans hPhi.2.1)
  have hc : ConvexOn ℝ (Ici (0 : ℝ)) psi :=
    (levy_laplace_exponent_convexOn_nonnegative L).congr (show EqOn L.ψ psi (Ici 0) from hexp)
  have hm : MonotoneOn (fun theta : ℝ => psi theta / theta) (Ioi 0) := by
    intro x hx y hy hxy
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    simpa only [hPsi0,sub_zero] using hc.secant_mono (show (0:ℝ) ∈ Ici (0:ℝ) from show (0:ℝ) ≤ 0 from le_rfl)
      hx'.le hy'.le hx'.ne' hy'.ne' hxy
  have hS := extendedRightSlopeNonnegativeIffExponentV1 psi drift hPsi0 hm hDerivative
  constructor
  · rw [← heq,hSign]
    exact ⟨fun h => hS.mpr (fun t ht => hexp t ht ▸ h t ht),
      fun h t ht => (hexp t ht).symm ▸ hS.mp h t ht⟩
  · refine ⟨hS.mp,?_⟩
    intro x hx
    let tau := Kyprianou.Ch03.firstHittingTime L.X (Ioi x)
    have hh (w : NullMeasurableSpace Omega P) : tau w ≠ ⊤ → ∃ u : NNReal, tau w = (u : WithTop NNReal) :=
      fun h => by obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp h; exact ⟨u,hu.symm⟩
    let finiteTime (w : NullMeasurableSpace Omega P) : NNReal :=
      if h : tau w ≠ ⊤ then Classical.choose (hh w h) else 0
    have ht0 := hTail x hx finiteTime (fun w h => by
      have hp : tau w ≠ ⊤ := by simpa [tau] using h
      change tau w = (finiteTime w : WithTop NNReal)
      dsimp only [finiteTime]
      rw [dif_pos hp]
      exact Classical.choose_spec (hh w hp))
    have htcomp : (P.completion {w : NullMeasurableSpace Omega P | tau w ≠ ⊤}).toReal =
        Real.exp (-phi*x) := by simpa [tau] using ht0
    have eMeasure : P {w : Omega | tau w ≠ ⊤} =
        P.completion {w : NullMeasurableSpace Omega P | tau w ≠ ⊤} := rfl
    have ht := (congrArg ENNReal.toReal eMeasure).trans htcomp
    rw [heq] at ht
    have hEq : {w : Omega | ∃ t : NNReal, x < X t w} =ᵐ[P]
        {w : Omega | tau w ≠ ⊤} := by
      filter_upwards [hpath,hX.2.1] with w hw hz
      have htau : tau w ≠ ⊤ ↔ ∃ t : NNReal, 0 < t ∧ x < L.X t w := by
        change Kyprianou.Ch03.firstHittingTime L.X (Ioi x) w ≠ ⊤ ↔ _
        rw [← lt_top_iff_ne_top]
        change sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | 0 < t ∧ x < L.X t w}) < ⊤ ↔ _
        rw [sInf_lt_iff]
        constructor
        · rintro ⟨u,⟨t,ht,rfl⟩,_⟩
          exact ⟨t,ht⟩
        · rintro ⟨t,ht⟩
          exact ⟨(t : WithTop NNReal),⟨t,ht,rfl⟩,WithTop.coe_lt_top t⟩
      apply propext
      change (∃ t : NNReal, x < X t w) ↔ tau w ≠ ⊤
      rw [htau]
      constructor
      · rintro ⟨t,h⟩
        have hp : 0 < t := by
          exact pos_of_ne_zero (fun ht => by rw [ht,hz] at h; exact (not_lt_of_ge hx) h)
        exact ⟨t,hp,(hw t).symm ▸ h⟩
      · rintro ⟨t,_,h⟩
        exact ⟨t,hw t ▸ h⟩
    have hp := measure_congr hEq
    exact (congrArg ENNReal.toReal hp).trans ht

open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem exercise73AllTimeSupremumObservableV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
    ∃ V : Omega → ENNReal, AEMeasurable V P ∧
      (∀ᵐ w ∂P, (∀ x : ℝ, 0 ≤ x → (ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w)) ∧
        (V w ≠ ⊤ ↔ BddAbove (range (fun t : NNReal => X t w))) ∧
        (V w ≠ ⊤ → (V w).toReal = sSup (range (fun t : NNReal => X t w)))) := by
  let V (w : Omega) : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (runningMaximum X (n:NNReal) w)
  have hm (n : ℕ) : AEMeasurable (fun w => runningMaximum X (n:NNReal) w) P :=
    Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX (fun _ => (n:NNReal)) aemeasurable_const
  refine ⟨V,AEMeasurable.iSup (fun n => (hm n).ennreal_ofReal),?_⟩
  filter_upwards [hX.2.1,hX.2.2.2.2] with w hz hw
  let f : NNReal → ℝ := fun t => X t w
  have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1
  have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
    rcases (hw t).2 with e | h
    · subst t
      exact ⟨0,by simp⟩
    · exact h
  have hb (t : NNReal) : BddAbove (f '' Icc 0 t) := by
    obtain ⟨B,hB⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
    refine ⟨B,?_⟩
    rintro y ⟨a,ha,rfl⟩
    exact hB ⟨⟨a,ha⟩,rfl⟩
  have hrng : (range f).Nonempty := ⟨f 0,⟨0,rfl⟩⟩
  have htail (x : ℝ) (hx : 0 ≤ x) : ENNReal.ofReal x < V w ↔ ∃ t : NNReal, x < X t w := by
    change ENNReal.ofReal x < ⨆ n : ℕ, ENNReal.ofReal (sSup (f '' Icc 0 (n:NNReal))) ↔ _
    rw [lt_iSup_iff]
    constructor
    · rintro ⟨n,hn⟩
      have hn' : x < sSup (f '' Icc 0 (n:NNReal)) := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mp hn
      obtain ⟨y,⟨t,_,rfl⟩,hy⟩ := exists_lt_of_lt_csSup (show (f '' Icc 0 (n:NNReal)).Nonempty from
        ⟨f 0,⟨0,⟨le_rfl,(by positivity)⟩,rfl⟩⟩) hn'
      exact ⟨t,hy⟩
    · rintro ⟨t,ht⟩
      obtain ⟨n,hn⟩ := exists_nat_ge t
      refine ⟨n,(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).mpr ?_⟩
      exact ht.trans_le (le_csSup (hb n) ⟨t,⟨(by positivity),hn⟩,rfl⟩)
  have hfin : V w ≠ ⊤ ↔ BddAbove (range f) := by
    constructor
    · intro h
      refine ⟨(V w).toReal,?_⟩
      rintro _ ⟨t,rfl⟩
      change f t ≤ (V w).toReal
      by_contra! hn
      have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
      rw [ENNReal.ofReal_toReal h] at e
      exact lt_irrefl _ e
    · rintro ⟨x,hx⟩
      have hx0 : 0 ≤ x := by simpa [f,hz] using hx (mem_range_self (0:NNReal))
      have hle : V w ≤ ENNReal.ofReal x := by
        by_contra! hn
        obtain ⟨t,ht⟩ := (htail x hx0).mp hn
        exact (not_lt_of_ge (hx (mem_range_self t))) ht
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨htail,hfin,?_⟩
  intro h
  have hB := hfin.mp h
  have hnon : 0 ≤ sSup (range f) := by simpa [f,hz] using le_csSup hB (mem_range_self (0:NNReal))
  apply le_antisymm
  · by_contra! hn
    have hlt : ENNReal.ofReal (sSup (range f)) < V w := by
      rw [← ENNReal.ofReal_toReal h]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnon).mpr hn
    obtain ⟨t,ht⟩ := (htail _ hnon).mp hlt
    exact (not_lt_of_ge (le_csSup hB (mem_range_self t))) ht
  · apply csSup_le hrng
    rintro _ ⟨t,rfl⟩
    by_contra! hn
    have e := (htail _ ENNReal.toReal_nonneg).mpr ⟨t,hn⟩
    rw [ENNReal.ofReal_toReal h] at e
    exact lt_irrefl _ e

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Classical
set_option autoImplicit false

private theorem expUpperTailExtendedRewardV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (V : Omega → ENNReal) (hV : Measurable V)
    (phi : ℝ) (hphi : 0 ≤ phi)
    (hTail : ∀ x : ℝ, 0 ≤ x → P.real {w | ENNReal.ofReal x < V w} = Real.exp (-phi*x)) :
    (phi = 0 → ∀ᵐ w ∂P, V w = ⊤) ∧
    (0 < phi → (∀ᵐ w ∂P, V w ≠ ⊤) ∧ ∀ beta : ℝ, 0 < beta →
       (∫ w, (if V w = ⊤ then 0 else Real.exp (-beta * (V w).toReal)) ∂P) =
         phi / (beta + phi)) := by
  let T (x : ℝ) : Set Omega := {w | ENNReal.ofReal x < V w}
  have hTm (x : ℝ) : MeasurableSet (T x) := measurableSet_lt measurable_const hV
  constructor
  · intro hp
    have hae (n : ℕ) : ∀ᵐ w ∂P, w ∈ T n := by
      apply (mem_ae_iff_prob_eq_one (hTm n)).mpr
      have ht : P.real (T n) = 1 := by
        have h := hTail (n:ℝ) (by positivity)
        simpa only [T,hp,neg_zero,zero_mul,Real.exp_zero] using h
      have he := congrArg ENNReal.ofReal ht
      simpa only [ofReal_measureReal (measure_ne_top P _),ENNReal.ofReal_one] using he
    filter_upwards [ae_all_iff.mpr hae] with w hw
    by_contra! hf
    obtain ⟨n,hn⟩ := exists_nat_ge (V w).toReal
    have h : V w ≤ ENNReal.ofReal (n:ℝ) := by
      rw [← ENNReal.ofReal_toReal hf]
      exact ENNReal.ofReal_le_ofReal hn
    exact (not_lt_of_ge h) (hw n)
  · intro hp
    have hfin : ∀ᵐ w ∂P, V w ≠ ⊤ := by
      apply ae_iff.mpr
      push Not
      let B : Set Omega := {w | V w = ⊤}
      change P B = 0
      by_contra! hn
      let r := P.real B
      have hr : 0 < r := ENNReal.toReal_pos hn (measure_ne_top P _)
      have h1 : r ≤ 1 := by
        calc
          r ≤ (P univ).toReal := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (subset_univ B))
          _ = 1 := by simp
      let t := (1 - Real.log r)/phi
      have ht : 0 ≤ t := div_nonneg (by linarith [Real.log_nonpos hr.le h1]) hp.le
      have hb : r ≤ P.real (T t) :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (fun w hw => by
          change V w = ⊤ at hw
          change ENNReal.ofReal t < V w
          rw [hw]
          exact ENNReal.ofReal_lt_top))
      have he : -phi*t = Real.log r - 1 := by
        dsimp [t]
        field_simp
        <;> ring
      have hl : P.real (T t) < r := by
        rw [show P.real (T t) = Real.exp (-phi*t) from hTail t ht,he]
        calc
          Real.exp (Real.log r - 1) < Real.exp (Real.log r) :=
            Real.exp_lt_exp.mpr (by linarith)
          _ = r := Real.exp_log hr
      exact (not_lt_of_ge hb) hl
    refine ⟨hfin,?_⟩
    intro beta hb
    let f : Omega → ℝ := fun w => (V w).toReal
    have hm : Measurable f := hV.ennreal_toReal
    let D := Measure.map f P
    let _ : IsProbabilityMeasure D := Measure.isProbabilityMeasure_map hm.aemeasurable
    let _ : IsProbabilityMeasure (expMeasure phi) := isProbabilityMeasure_expMeasure hp
    have hD : D = expMeasure phi := by
      apply AvramDividend.Classical.avram_a06_finite_real_measures_eq_of_Ioi
      · simp
      · intro x
        rw [← ofReal_measureReal (measure_ne_top D (Ioi x)),
          ← ofReal_measureReal (measure_ne_top (expMeasure phi) (Ioi x))]
        congr 1
        have hExp : (expMeasure phi).real (Ioi x) =
            1 - (if 0 ≤ x then 1-Real.exp (-(phi*x)) else 0) := by
          rw [← compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,
            ← cdf_eq_real,cdf_expMeasure_eq hp]
        rw [hExp,show D.real (Ioi x) = P.real (f ⁻¹' Ioi x) from by
          unfold Measure.real
          rw [show D = Measure.map f P from rfl,Measure.map_apply hm measurableSet_Ioi]]
        by_cases hx : 0 ≤ x
        · rw [if_pos hx,show P.real (f ⁻¹' Ioi x) = P.real (T x) from by
            apply congrArg ENNReal.toReal
            apply measure_congr
            filter_upwards [hfin] with w hf
            apply propext
            change x < (V w).toReal ↔ ENNReal.ofReal x < V w
            calc
              x < (V w).toReal ↔ ENNReal.ofReal x < ENNReal.ofReal (V w).toReal :=
                (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx).symm
              _ ↔ _ := by rw [ENNReal.ofReal_toReal hf]]
          rw [show P.real (T x) = _ from hTail x hx, sub_sub_cancel,neg_mul]
        · have hs : f ⁻¹' Ioi x = univ := by
            apply eq_univ_of_forall
            intro w
            exact (lt_of_not_ge hx).trans_le ENNReal.toReal_nonneg
          rw [if_neg hx,hs,probReal_univ,sub_zero]
    have hi : (∫ w, (if V w = ⊤ then 0 else Real.exp (-beta * (V w).toReal)) ∂P) =
        ∫ w, Real.exp (-beta*f w) ∂P := by
      apply integral_congr_ae
      filter_upwards [hfin] with w hw
      simp [hw,f]
    rw [hi,← integral_map hm.aemeasurable (show AEStronglyMeasurable (fun y : ℝ => Real.exp (-beta*y)) D from by fun_prop)]
    change (∫ y : ℝ, Real.exp (-beta*y) ∂D) = _
    rw [hD]
    change mgf id (gammaMeasure 1 phi) (-beta) = _
    rw [(Kyprianou.Ch06.gammaRealMomentGeneratingFunction 1 phi (by norm_num) hp
      (-beta) (by linarith)).2,Real.rpow_one,sub_neg_eq_add,add_comm phi beta]

open MeasureTheory ProbabilityTheory Filter Set
open Kyprianou.Ch06 Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem driftRegimesFromWholePathBoundsV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNot : ¬ ∀ᵐ w ∂P, Monotone (fun t : NNReal => -X t w)) :
    let U (w : Omega) := BddAbove (range (fun t => X t w))
    let D (w : Omega) := BddBelow (range (fun t => X t w))
    ((∀ᵐ w ∂P, U w) → DriftsToNegInfinity P X) ∧
      ((∀ᵐ w ∂P, ¬ U w) → 0 < P {w | D w} → DriftsToPosInfinity P X) ∧
      ((∀ᵐ w ∂P, ¬ U w) → (∀ᵐ w ∂P, ¬ D w) → OscillatesAtInfinity P X) := by
  dsimp only
  classical
  let U (w : Omega) := BddAbove (range (fun t => X t w))
  let D (w : Omega) := BddBelow (range (fun t => X t w))
  have hNT : IsNontrivialLevyProcess P X := by
    by_contra! h
    unfold IsNontrivialLevyProcess at h
    push Not at h
    obtain ⟨D,hD,eval,_,heval⟩ := markedClockCountableRightEvaluation
    letI : Countable D := hD.to_subtype
    have ha (t : D) : ∀ᵐ w ∂P, X t w = 0 :=
      (measure_eq_zero_iff_ae_notMem.mp (h t)).mono (fun _ hw => not_not.mp hw)
    apply hNot
    filter_upwards [hX.2.2.2.2,ae_all_iff.mpr ha] with w hw hz
    have hAll (t : NNReal) : X t w = 0 := by
      have hA := heval (fun t => X t w) (fun t => (hw t).1) t
      have hZ := heval (fun _ => (0:ℝ)) (fun _ => continuousWithinAt_const) t
      rw [show (fun q : D => X q w) = (fun _ => (0:ℝ)) from funext hz,hZ] at hA
      exact hA.symm
    intro s t _
    simp [hAll]
  obtain ⟨h1,h2,h3⟩ := driftingOscillatingIntegralTrichotomy P X hX
  have htri : DriftsToNegInfinity P X ∨ DriftsToPosInfinity P X ∨ OscillatesAtInfinity P X := by
    by_cases hn : nonnegativeSignIntegral P X = ⊤
    · by_cases hp : nonpositiveSignIntegral P X = ⊤
      · exact Or.inr (Or.inr (h3 hn hp hNT))
      · exact Or.inr (Or.inl (h2 (lt_top_iff_ne_top.mpr hp)))
    · exact Or.inl (h1 (lt_top_iff_ne_top.mpr hn))
  have compact (s : Bool) : ∀ᵐ w ∂P, ∀ t : NNReal,
      BddAbove ((fun u => if s then X u w else -X u w) '' Icc 0 t) := by
    cases s
    · filter_upwards [hX.2.2.2.2] with w hw
      let f (u : NNReal) := -X u w
      have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1.neg
      have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
        rcases (hw t).2 with e | ⟨a,ha⟩
        · subst t; exact ⟨0,by simp⟩
        · exact ⟨-a,ha.neg⟩
      intro t
      obtain ⟨M,hM⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
      refine ⟨M,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact hM ⟨⟨u,hu⟩,rfl⟩
    · filter_upwards [hX.2.2.2.2] with w hw
      let f (u : NNReal) := X u w
      have hr (t : NNReal) : Tendsto f (nhdsWithin t (Ici t)) (nhds (f t)) := (hw t).1
      have hl (t : NNReal) : ∃ l : ℝ, Tendsto f (nhdsWithin t (Iio t)) (nhds l) := by
        rcases (hw t).2 with e | ha
        · subst t; exact ⟨0,by simp⟩
        · exact ha
      intro t
      obtain ⟨M,hM⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr hl t
      refine ⟨M,?_⟩
      rintro _ ⟨u,hu,rfl⟩
      exact hM ⟨⟨u,hu⟩,rfl⟩
  have hNU (h : DriftsToNegInfinity P X) : ∀ᵐ w ∂P, U w := by
    filter_upwards [h,compact true] with w hw hc
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atBot.mp hw (0:ℝ))
    obtain ⟨M,hM⟩ := hc T
    refine ⟨max M 0,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases ht : t ≤ T
    · exact (show X t w ≤ M from hM ⟨t,⟨by positivity,ht⟩,rfl⟩).trans (le_max_left _ _)
    · exact (hT t (le_of_not_ge ht)).trans (le_max_right _ _)
  have hPD (h : DriftsToPosInfinity P X) : ∀ᵐ w ∂P, D w := by
    filter_upwards [h,compact false] with w hw hc
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hw (0:ℝ))
    obtain ⟨M,hM⟩ := hc T
    refine ⟨min (-M) 0,?_⟩
    rintro _ ⟨t,rfl⟩
    by_cases ht : t ≤ T
    · exact (min_le_left _ _).trans (neg_le.mpr (show -X t w ≤ M from hM ⟨t,⟨by positivity,ht⟩,rfl⟩))
    · exact (min_le_right _ _).trans (hT t (le_of_not_ge ht))
  have hND (h : DriftsToNegInfinity P X) : ∀ᵐ w ∂P, ¬ D w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atBot.mp hw (M-1))
    have hv := hM (mem_range_self T)
    have hq := hT T le_rfl
    linarith
  have hPU (h : DriftsToPosInfinity P X) : ∀ᵐ w ∂P, ¬ U w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hw (M+1))
    have hv := hM (mem_range_self T)
    have hq := hT T le_rfl
    linarith
  have hOU (h : OscillatesAtInfinity P X) : ∀ᵐ w ∂P, ¬ U w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨t,_,ht⟩ := hw.1 (M+1) 0
    have hv := hM (mem_range_self t)
    linarith
  have hOD (h : OscillatesAtInfinity P X) : ∀ᵐ w ∂P, ¬ D w := by
    filter_upwards [h] with w hw
    rintro ⟨M,hM⟩
    obtain ⟨t,_,ht⟩ := hw.2 (1-M) 0
    have hv := hM (mem_range_self t)
    linarith
  have notBoth (A : Omega → Prop) (hA : ∀ᵐ w ∂P, A w) (hnA : ∀ᵐ w ∂P, ¬ A w) : False := by
    obtain ⟨w,hw,hnw⟩ := (hA.and hnA).exists
    exact hnw hw
  refine ⟨?_,?_,?_⟩
  · intro hU
    rcases htri with h|h|h
    · exact h
    · exact (notBoth U hU (hPU h)).elim
    · exact (notBoth U hU (hOU h)).elim
  · intro hnU hpD
    have hnone (h : ∀ᵐ w ∂P, ¬ D w) : False :=
      hpD.ne' (measure_eq_zero_iff_ae_notMem.mpr h)
    rcases htri with h|h|h
    · exact (hnone (hND h)).elim
    · exact h
    · exact (hnone (hOD h)).elim
  · intro hnU hnD
    rcases htri with h|h|h
    · exact (notBoth U (hNU h) hnU).elim
    · exact (notBoth D (hPD h) hnD).elim
    · exact h

open Filter Set
open scoped Topology
set_option autoImplicit false

private theorem stableLaplaceExtendedSlopeIsZeroV1
    (psi : ℝ → ℝ) (alpha c : ℝ) (ha : 1 < alpha)
    (hf : ∀ theta : ℝ, 0 ≤ theta → psi theta = c * theta ^ alpha)
    (d : WithBot ℝ)
    (hd : Tendsto (fun theta : ℝ => (((psi theta - psi 0) / theta : ℝ) : WithBot ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds d)) : d = (0 : WithBot ℝ) := by
  have hpos : 0 < alpha - 1 := sub_pos.mpr ha
  have hpsi0 : psi 0 = 0 := by rw [hf 0 le_rfl, Real.zero_rpow (ne_of_gt (by linarith : 0 < alpha)), mul_zero]
  have hc : ContinuousAt (fun theta : ℝ => c * theta ^ (alpha - 1)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 (alpha-1) (Or.inr hpos.le))
  have ht : Tendsto (fun theta : ℝ => c * theta ^ (alpha - 1))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have z : c * (0:ℝ) ^ (alpha-1) = 0 := by rw [Real.zero_rpow (ne_of_gt hpos), mul_zero]
    simpa only [z] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hct : Continuous (fun x : ℝ => (x : WithBot ℝ)) := WithBot.continuous_coe
  have hto := (hct.continuousAt (x := (0:ℝ))).tendsto.comp ht
  have he : (fun theta : ℝ => (↑((psi theta - psi 0) / theta) : WithBot ℝ)) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun theta : ℝ => (↑(c * theta ^ (alpha-1)) : WithBot ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with theta htheta
    have hp : 0 < theta := htheta
    rw [hf theta hp.le,hpsi0,sub_zero,mul_div_assoc, Real.rpow_sub hp, Real.rpow_one]
  exact tendsto_nhds_unique hd (hto.congr' he.symm)

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (psi : Real → Real) (Phi0 : Real) (drift : WithBot Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hSpectralNegative : Pi (Set.Ioi 0) = 0)
    (hNotNegativeSubordinator :
      ¬ ∀ᵐ omega ∂P, Monotone (fun t : NNReal => -X t omega))
    (hLaplace : ∀ theta : Real, 0 ≤ theta →
       (∫ omega, Real.exp (theta * X 1 omega) ∂P) =
         Real.exp (psi theta))
    (hPsi0 : psi 0 = 0)
    (hDerivative : Tendsto
      (fun theta : Real =>
        (((psi theta - psi 0) / theta : Real) : WithBot Real))
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds drift))
    (hPhi : 0 ≤ Phi0 ∧ psi Phi0 = 0 ∧
       ∀ theta : Real, 0 ≤ theta → psi theta = 0 → theta ≤ Phi0) :
    let infFinite : Omega → Prop := fun omega =>
      ∃ M : Real, ∀ t : NNReal, -M ≤ X t omega
    let supFinite : Omega → Prop := fun omega =>
      ∃ M : Real, ∀ t : NNReal, X t omega ≤ M
    let infimum : Omega → Real := fun omega =>
      sInf {x : Real | ∃ t : NNReal, x = X t omega}
    let supremum : Omega → Real := fun omega =>
      sSup {x : Real | ∃ t : NNReal, x = X t omega}
    ((∀ beta : Real, 0 < beta →
       ((drift < 0 →
          (∫ omega, if infFinite omega
            then Real.exp (beta * infimum omega) else 0 ∂P) = 0) ∧
        (∀ d : Real, drift = (d : WithBot Real) → 0 ≤ d →
          (∫ omega, if infFinite omega
            then Real.exp (beta * infimum omega) else 0 ∂P) =
               d * beta / psi beta))) ∧
     (∀ beta : Real, 0 < beta →
       ((drift < 0 →
         (∫ omega, if supFinite omega
           then Real.exp (-beta * supremum omega) else 0 ∂P) =
           Phi0 / (beta + Phi0)) ∧
        ((0 : WithBot Real) ≤ drift →
         (∫ omega, if supFinite omega
           then Real.exp (-beta * supremum omega) else 0 ∂P) = 0))) ∧
     ((0 : WithBot Real) < drift → DriftsToPosInfinity P X) ∧
     (drift < 0 → DriftsToNegInfinity P X) ∧
     (drift = (0 : WithBot Real) → OscillatesAtInfinity P X) ∧
     (∀ alpha c : Real, 1 < alpha → alpha < 2 → 0 < c →
       (∀ theta : Real, 0 ≤ theta → psi theta = c * theta ^ alpha) →
       OscillatesAtInfinity P X)) := by
  classical
  dsimp only
  let infFinite : Omega → Prop := fun w => ∃ M : ℝ, ∀ t : NNReal, -M ≤ X t w
  let supFinite : Omega → Prop := fun w => ∃ M : ℝ, ∀ t : NNReal, X t w ≤ M
  let infimum : Omega → ℝ := fun w => sInf {x : ℝ | ∃ t : NNReal, x = X t w}
  let supremum : Omega → ℝ := fun w => sSup {x : ℝ | ∃ t : NNReal, x = X t w}
  let f (beta : ℝ) (w : Omega) :=
    if infFinite w then Real.exp (beta * infimum w) else 0
  let g (beta : ℝ) (w : Omega) :=
    if supFinite w then Real.exp (-beta * supremum w) else 0
  have hInf := exercise73InfimumFactorAndMeasV1 P X b sigma2 Pi psi drift
    hX hTriplet hSpectralNegative hNotNegativeSubordinator hLaplace hPsi0 hDerivative
  obtain ⟨hPhiZero,hPsiPos,hTail⟩ := exercise73StrictAllTimePassageV1 P X b sigma2 Pi psi Phi0 drift
    hX hTriplet hSpectralNegative hNotNegativeSubordinator hLaplace hPsi0 hDerivative hPhi
  obtain ⟨V,hV,hObs⟩ := exercise73AllTimeSupremumObservableV1 P X hX
  let W := hV.mk V
  have hW : Measurable W := hV.measurable_mk
  have hWV : V =ᵐ[P] W := hV.ae_eq_mk
  have hWTail (x : ℝ) (hx : 0 ≤ x) : P.real {w | ENNReal.ofReal x < W w} =
      Real.exp (-Phi0*x) := by
    have he : {w | ENNReal.ofReal x < W w} =ᵐ[P] {w | ∃ t : NNReal, x < X t w} := by
      filter_upwards [hObs,hWV] with w hw he
      apply propext
      change ENNReal.ofReal x < W w ↔ _
      rw [← he]
      exact hw.1 x hx
    exact (congrArg ENNReal.toReal (measure_congr he)).trans (hTail x hx)
  obtain ⟨hWtop,hWfin⟩ := expUpperTailExtendedRewardV1 P W hW Phi0 hPhi.1 hWTail
  have hSupB (w : Omega) : supFinite w ↔ BddAbove (range (fun t : NNReal => X t w)) := by
    constructor
    · rintro ⟨M,hM⟩
      exact ⟨M,by rintro _ ⟨t,rfl⟩; exact hM t⟩
    · rintro ⟨M,hM⟩
      exact ⟨M,fun t => hM (mem_range_self t)⟩
  have hFinObs : ∀ᵐ w ∂P, (W w ≠ ⊤ ↔ supFinite w) ∧
      (W w ≠ ⊤ → (W w).toReal = supremum w) := by
    filter_upwards [hObs,hWV] with w hw he
    rw [← he]
    have hr : range (fun t : NNReal => X t w) = {x : ℝ | ∃ t : NNReal, x = X t w} := by
      ext x
      constructor <;> rintro ⟨t,ht⟩ <;> exact ⟨t,ht.symm⟩
    rw [show supremum w = sSup (range (fun t : NNReal => X t w)) from congrArg sSup hr.symm]
    exact ⟨hw.2.1.trans (hSupB w).symm,hw.2.2⟩
  have hReward (beta : ℝ) : g beta =ᵐ[P] (fun w => if W w = ⊤ then 0
      else Real.exp (-beta * (W w).toReal)) := by
    filter_upwards [hFinObs] with w hw
    by_cases ht : W w = ⊤
    · have hn : ¬ supFinite w := fun h => (hw.1.mpr h) ht
      simp [g,hn,ht]
    · simp [g,ht,hw.1.mp ht,hw.2 ht]
  have hUpper (h : drift < 0) : ∀ᵐ w ∂P, BddAbove (range (fun t => X t w)) := by
    have hp : 0 < Phi0 := lt_of_le_of_ne hPhi.1
      (fun he => (not_le_of_gt h) (hPhiZero.mp he.symm))
    filter_upwards [(hWfin hp).1,hFinObs] with w hw ho
    exact (hSupB w).mp (ho.1.mp hw)
  have hUnUpper (h : 0 ≤ drift) : ∀ᵐ w ∂P, ¬ BddAbove (range (fun t => X t w)) := by
    filter_upwards [hWtop (hPhiZero.mpr h),hFinObs] with w hw ho hu
    exact (ho.1.mpr ((hSupB w).mpr hu)) hw
  have hFN : 0 ≤ᵐ[P] f 1 := Filter.Eventually.of_forall (fun w => by
    change 0 ≤ if infFinite w then Real.exp ((1:ℝ) * infimum w) else 0
    split_ifs <;> positivity)
  have hFI : Integrable (f 1) P := by
    apply (integrable_const (1:ℝ)).mono' (hInf 1 zero_lt_one).1.aestronglyMeasurable
    filter_upwards [hX.2.1] with w hw
    change ‖if infFinite w then Real.exp ((1:ℝ) * infimum w) else 0‖ ≤ 1
    split_ifs with hh
    · obtain ⟨M,hM⟩ := hh
      have hB : BddBelow {x : ℝ | ∃ t : NNReal, x = X t w} :=
        ⟨-M,by rintro _ ⟨t,rfl⟩; exact hM t⟩
      have h0 : infimum w ≤ 0 := by
        have h := csInf_le hB (show X 0 w ∈ {x : ℝ | ∃ t : NNReal, x = X t w} from ⟨0,rfl⟩)
        exact h.trans_eq hw
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by simpa using h0)
    · simp
  have hLow (h : 0 < drift) : 0 < P {w | BddBelow (range (fun t => X t w))} := by
    have hn : drift ≠ ⊥ := fun he => by rw [he] at h; exact (not_lt_of_ge bot_le) h
    obtain ⟨d,hd⟩ := WithBot.ne_bot_iff_exists.mp hn
    have hd0 : 0 < d := WithBot.coe_lt_coe.mp (hd.symm ▸ h)
    have hψ : 0 < psi 1 := by
      apply lt_of_le_of_ne (hPsiPos h.le 1 zero_le_one)
      intro he
      have hh := hPhi.2.2 1 zero_le_one he.symm
      rw [hPhiZero.mpr h.le] at hh
      linarith
    have hp : 0 < ∫ w, f 1 w ∂P := by
      have hI := (hInf 1 zero_lt_one).2.2 d hd.symm hd0.le
      change (∫ w, f 1 w ∂P) = _ at hI
      rw [hI]
      positivity
    have hS := (integral_pos_iff_support_of_nonneg_ae hFN hFI).mp hp
    have he : Function.support (f 1) =
        {w | BddBelow (range (fun t => X t w))} := by
      ext w
      change (if infFinite w then Real.exp ((1:ℝ)*infimum w) else 0) ≠ 0 ↔ _
      by_cases hh : infFinite w
      · rw [if_pos hh]
        have hB : BddBelow (range (fun t => X t w)) := by
          obtain ⟨M,hM⟩ := hh
          exact ⟨-M,by rintro _ ⟨t,rfl⟩; exact hM t⟩
        exact iff_of_true (Real.exp_ne_zero _) hB
      · rw [if_neg hh]
        suffices hn : ¬ BddBelow (range (fun t => X t w)) by tauto
        rintro ⟨M,hM⟩
        exact hh ⟨-M,fun t => by simpa only [neg_neg] using hM (mem_range_self t)⟩
    rwa [he] at hS
  have hUnLow (h : drift = (0 : WithBot ℝ)) : ∀ᵐ w ∂P, ¬ BddBelow (range (fun t => X t w)) := by
    have hi := (hInf 1 zero_lt_one).2.2 0 h (le_refl (0:ℝ))
    change (∫ w, f 1 w ∂P) = _ at hi
    simp only [zero_mul,zero_div] at hi
    have he := (integral_eq_zero_iff_of_nonneg_ae hFN hFI).mp hi
    filter_upwards [he] with w hw hB
    have hb : infFinite w := by
      obtain ⟨M,hM⟩ := hB
      exact ⟨-M,fun t => by simpa only [neg_neg] using hM (mem_range_self t)⟩
    exact Real.exp_ne_zero ((1:ℝ) * infimum w)
      (by change f 1 w = (0:ℝ) at hw; simpa only [f,if_pos hb] using hw)
  obtain ⟨hNeg,hPos,hOsc⟩ := driftRegimesFromWholePathBoundsV1 P X hX hNotNegativeSubordinator
  have hOscZero (h : drift = (0 : WithBot ℝ)) : OscillatesAtInfinity P X :=
    hOsc (hUnUpper (by rw [h])) (hUnLow h)
  refine ⟨fun beta hb => (hInf beta hb).2,?_,fun h => hPos (hUnUpper h.le) (hLow h),
    fun h => hNeg (hUpper h),hOscZero,?_⟩
  · intro beta hb
    have hi := integral_congr_ae (hReward beta)
    constructor
    · intro h
      have hp : 0 < Phi0 := lt_of_le_of_ne hPhi.1
        (fun he => (not_le_of_gt h) (hPhiZero.mp he.symm))
      exact hi.trans ((hWfin hp).2 beta hb)
    · intro h
      apply hi.trans
      rw [← integral_zero]
      apply integral_congr_ae
      filter_upwards [hWtop (hPhiZero.mpr h)] with w hw
      simp [hw]
  · intro alpha c ha _ _ hs
    exact hOscZero (stableLaplaceExtendedSlopeIsZeroV1 psi alpha c ha hs drift hDerivative)
