-- Prove2me | solution 1 for Noba2021.Bridges.stoppingBarrierCashHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:21:00.552732+00:00
-- url     : https://prove2.me/submissions/649ddecf-fa22-4c15-9b2e-2218950d214a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0f.hex_27.Thm_Noba2021_Bridges_canonicalBarrierCashMatchesModel
import Theorems.hex_2e.hex_14.Thm_Noba2021_Bridges_canonicalCashAfterSilentAnchor
import Theorems.hex_38.hex_2b.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernel
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Theorems.hex_74.hex_f5.Thm_Noba2021_Bridges_bandContainedPrefixNoCash
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a q x : ℝ) (ha : 0 < a) (hq : 0 < q)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t:WithTop ℝ≥0)<τ ω → x+M.X t ω∈Icc 0 a)
    (hValue : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      τ ω=(s:WithTop ℝ≥0) → U ω=x+M.X s ω) :
    dividendNPV P q (barrier M a x)=∫⁻ ω,
      ENNReal.ofReal (disc q (τ ω))*dividendNPV P q (barrier M a (U ω)) ∂P ∧
    injectionNPV P q (barrier M a x)=∫⁻ ω,
      ENNReal.ofReal (disc q (τ ω))*injectionNPV P q (barrier M a (U ω)) ∂P := by
  obtain ⟨K,L,hK,hL,hF,hMeans⟩ :=
    Noba2021.Bridges.canonicalBarrierCashMatchesModel M a q ha hq
  obtain ⟨Eval,hEval,hEvt⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let S := {ω | τ ω ≠ ⊤}
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
  let π := barrier M a x
  have Hπ := (Noba2021.reflection_exists P F M a x (Or.inl ha)).1
  have hp : ∀ᵐ ω ∂P,
      discountedIntegral q (fun t => π.L t ω)=ENNReal.ofReal (disc q (τ ω))*K (U ω,V ω) ∧
      discountedIntegral q (fun t => π.R t ω)=ENNReal.ofReal (disc q (τ ω))*L (U ω,V ω) := by
    filter_upwards [Hπ.1.2.2,Hπ.2,M.levy.cadlag_ae,hBefore,hValue] with ω ho hb hCad hB hV
    let p (t : ℝ≥0) := M.X t ω
    let Q (t : ℝ≥0) := x+p t
    let Y (t : ℝ) := if t<0 then 0 else Q t.toNNReal
    have hY : PathHyp Y a := Noba2021.Bridges.initialAtomPathHyp p hCad x a ha
    have hpMeas : Measurable p := by
      have H := hEval.comp (measurable_const.prodMk measurable_id :
        Measurable (fun t : ℝ≥0 => (p,t)))
      have HE : (fun t => Eval (p,t))=p := funext (fun t => hEvt p (fun u => (hCad u).1) t)
      exact HE ▸ H
    have hYm : Measurable Y := Measurable.ite measurableSet_Iio measurable_const
      (measurable_const.add (hpMeas.comp continuous_real_toNNReal.measurable))
    obtain ⟨A,B,hA0,hB0,hAB,hC,hAm,hBm,_⟩ :=
      Noba2021.Bridges.policyBarrierPathBundle Q _ _ a ha.le ho.1 ho.2.1 ho.2.2.1
        ho.2.2.2.1 ho.2.2.2.2.1 ho.2.2.2.2.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
    have hBeforeY (v : ℝ) (hv : (v.toNNReal:WithTop ℝ≥0)<τ ω) : Y v∈Icc 0 a := by
      by_cases h : v<0
      · rw [show Y v=0 from if_pos h]
        exact ⟨le_rfl,ha.le⟩
      · rw [show Y v=x+p v.toNNReal from if_neg h]
        exact hB v.toNNReal hv
    have hLπ : (fun t : ℝ≥0 => A t)=fun t => π.L t ω := funext (fun t => (hAB t).1)
    have hRπ : (fun t : ℝ≥0 => B t)=fun t => π.R t ω := funext (fun t => (hAB t).2)
    cases ht : τ ω with
    | top =>
      have hAll (v : ℝ) : Y v∈Icc 0 a := hBeforeY v (by rw [ht]; exact WithTop.coe_lt_top _)
      obtain ⟨hAe,hBe⟩ := Noba2021.Bridges.largerBandCanonicalMatch Y a hY A B
        hA0 hB0 hC hAm hBm
      have h0 (t : ℝ≥0) : π.L t ω=0 ∧ π.R t ω=0 := by
        have H := Noba2021.Bridges.bandContainedPrefixNoCash Y a t (fun s _ => hAll s) t le_rfl
        exact ⟨(hAB t).1.symm.trans ((congrFun hAe _).trans H.1),
          (hAB t).2.symm.trans ((congrFun hBe _).trans H.2)⟩
      have hZ : discountedIntegral q (fun _ : ℝ≥0 => (0:ℝ))=0 := by
        rw [Noba2021.Bridges.cashCumulativeLaplace _ monotone_const le_rfl
          (fun _ => continuousWithinAt_const) q hq]
        simp
      simp only [ht,disc,if_true,ENNReal.ofReal_zero,zero_mul,funext (fun t => (h0 t).1),
        funext (fun t => (h0 t).2),hZ,and_self]
    | coe r =>
      let p' (t : ℝ≥0) := p (r+t)-p r
      let Z (v : ℝ) := if v<0 then 0 else U ω+p' v.toNNReal
      have hUval : U ω=x+p r := hV r ht
      have hShift := (Noba2021.Bridges.cadlagTimeShift p hCad r).1
      have hz : PathHyp Z a := Noba2021.Bridges.initialAtomPathHyp p' hShift (U ω) a ha
      have hZY (v : ℝ) : Z v=if v<0 then 0 else Y ((r:ℝ)+v) := by
        by_cases h : v<0
        · simp [Z,h]
        · have hv : 0≤v := le_of_not_gt h
          have hr : 0≤(r:ℝ)+v := by positivity
          have hv' : ((r:ℝ)+v).toNNReal = r+v.toNNReal := by
            apply NNReal.coe_injective
            rw [NNReal.coe_add,Real.coe_toNNReal _ hr,Real.coe_toNNReal _ hv]
          simp only [Z,if_neg h]
          change U ω+p' v.toNNReal=Y ((r:ℝ)+v)
          rw [show Y ((r:ℝ)+v)=x+p ((r:ℝ)+v).toNNReal from if_neg hr.not_gt,hUval,hv']
          unfold p'; ring
      have hPrior (v : ℝ) (hv : v<(r:ℝ)) : Y v∈Icc 0 a := by
        by_cases h : v<0
        · rw [show Y v=0 from if_pos h]; exact ⟨le_rfl,ha.le⟩
        · apply hBeforeY
          rw [ht]
          exact WithTop.coe_lt_coe.mpr (by
            have hh := (Real.toNNReal_lt_toNNReal_iff (show 0<(r:ℝ) by linarith)).mpr hv
            simpa only [Real.toNNReal_coe] using hh)
      have H := Noba2021.Bridges.canonicalCashAfterSilentAnchor Y Z r a q hY hz hYm hZY A B
        hA0 hB0 hC hAm hBm hPrior
      have hVV : V ω=p' := by
        funext t
        change M.X ((s ω)+t) ω-M.X (s ω) ω=p' t
        simp only [s,ht,WithTop.untopD_coe,p',p]
      obtain ⟨hk,hl⟩ := hF (U ω) p' hShift
      change K (U ω,p')=discountedIntegral q (fun t => Lst Z a t) at hk
      change L (U ω,p')=discountedIntegral q (fun t => Rst Z a t) at hl
      rw [hLπ,hRπ,← hk,← hl] at H
      simpa only [ht,hVV,disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe] using H
  have hDK := Noba2021.Bridges.stoppedStateFutureDiscountedKernel M τ hτ U hU K hK q hq
  have hDL := Noba2021.Bridges.stoppedStateFutureDiscountedKernel M τ hτ U hU L hL q hq
  have hSm : MeasurableSet S := by
    exact (hτ.measurable.mono hτ.measurableSpace_le le_rfl) (measurableSet_singleton (⊤ : WithTop ℝ≥0)) |>.compl
  have hRestrict (f : Ω → ℝ≥0∞) :
      (∫⁻ ω in S, ENNReal.ofReal (disc q (τ ω))*f ω ∂P) =
        ∫⁻ ω, ENNReal.ofReal (disc q (τ ω))*f ω ∂P := by
    have H := lintegral_add_compl (μ:=P) (fun ω => ENNReal.ofReal (disc q (τ ω))*f ω) hSm
    have hZ : (∫⁻ ω in Sᶜ, ENNReal.ofReal (disc q (τ ω))*f ω ∂P)=0 := by
      rw [← lintegral_indicator hSm.compl]
      have hF : Sᶜ.indicator (fun ω => ENNReal.ofReal (disc q (τ ω))*f ω) = fun _ => 0 := by
        funext ω
        by_cases h : ω ∈ Sᶜ
        · rw [indicator_of_mem h]; have ht : τ ω=⊤ := by simpa [S] using h
          simp [ht,disc]
        · exact indicator_of_notMem h _
      simp [hF]
    rw [hZ,add_zero] at H
    exact H
  constructor
  · rw [show dividendNPV P q π = ∫⁻ ω, ENNReal.ofReal (disc q (τ ω))*K (U ω,V ω) ∂P
        from lintegral_congr_ae (hp.mono fun _ h => h.1)]
    rw [← hRestrict (fun ω => K (U ω,V ω)),hDK]
    simp_rw [(hMeans _).1]
    exact hRestrict _
  · rw [show injectionNPV P q π = ∫⁻ ω, ENNReal.ofReal (disc q (τ ω))*L (U ω,V ω) ∂P
        from lintegral_congr_ae (hp.mono fun _ h => h.2)]
    rw [← hRestrict (fun ω => L (U ω,V ω)),hDL]
    simp_rw [(hMeans _).2]
    exact hRestrict _
