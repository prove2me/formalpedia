-- Prove2me | solution 1 for Noba2021.Bridges.regularUpperExitLeftLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:25:33.777267+00:00
-- url     : https://prove2.me/submissions/1f29ba48-9f51-40f4-9e89-b8366c944287

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_15.hex_4f.Thm_Noba2021_Bridges_passageRightContinuousInLevel
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0<q) (ha : 0<a)
    (hUp : ∀ᵐ ω ∂P, firstAbove M.X 0 ω=0) :
    Tendsto (phiUp M q a) (𝓝[<] a) (𝓝 1) ∧ Tendsto (phiDown M q a) (𝓝[<] a) (𝓝 0) := by
  let W (b : ℝ) (t : ℝ≥0) (ω : Ω) := b+M.X t ω
  let U (b : ℝ) (ω : Ω) := firstAbove (W b) a ω
  let D (b : ℝ) (ω : Ω) := firstBelow (W b) 0 ω
  let G (b : ℝ) (ω : Ω) := if U b ω<D b ω then disc q (U b ω) else 0
  let H (b : ℝ) (ω : Ω) := if D b ω<U b ω then disc q (D b ω) else 0
  have E (b : ℝ) (ω : Ω) : U b ω=firstAbove M.X (a-b) ω := by
    unfold U W firstAbove
    congr 1
    ext t
    simp only [mem_setOf_eq,sub_lt_iff_lt_add,add_comm]
  have hShift : Tendsto (fun b : ℝ => a-b) (𝓝[<] a) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hC : ContinuousAt (fun x : ℝ => a-x) a := (continuous_const.sub continuous_id).continuousAt
      simpa only [sub_self] using hC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio a))
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact sub_pos.mpr (show b<a from hb)
  have hPath : ∀ᵐ ω ∂P, Tendsto (fun b => G b ω) (𝓝[<] a) (𝓝 1) ∧
      Tendsto (fun b => H b ω) (𝓝[<] a) (𝓝 0) := by
    filter_upwards [hUp,M.levy.cadlag_ae] with ω ho hc
    have hu := Noba2021.Bridges.passageRightContinuousInLevel (fun t => M.X t ω) 0
    have hl (b : ℝ) : firstAbove (fun t (_ : Unit) => M.X t ω) b ()=firstAbove M.X b ω := rfl
    simp_rw [hl,ho] at hu
    have hU : Tendsto (fun b : ℝ => (U b ω:ℝ≥0∞)) (𝓝[<] a) (𝓝 0) := by
      simpa only [E,Function.comp_def] using hu.comp hShift
    have h0 : W (a/2) 0 ω∈Icc 0 a := by
      simpa only [W,M.levy.start_zero,add_zero] using
        (show a/2∈Icc (0:ℝ) a from ⟨by linarith,by linarith⟩)
    obtain ⟨_,_,hD,_⟩ := Noba2021.Bridges.bandExitClassification (fun t => W (a/2) t ω) a ha h0
      (fun t => continuousWithinAt_const.add (hc t).1)
    have hD₀ : 0<D (a/2) ω := by
      by_contra! h
      have hh := hD 0 (le_antisymm h bot_le)
      simp only [W,M.levy.start_zero,add_zero] at hh
      linarith
    have hOrder : ∀ᶠ b : ℝ in 𝓝[<] a, U b ω<D b ω := by
      have hb : ∀ᶠ b : ℝ in 𝓝[<] a, a/2<b :=
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by linarith))
      filter_upwards [hU.eventually (gt_mem_nhds hD₀),hb] with b hu hb
      have h := (Noba2021.Bridges.strictPassageOrder (W (a/2)) (W b) ω 0 0 le_rfl
        (fun t => by unfold W; linarith)).2
      exact hu.trans_le h
    have hDisc : Tendsto (fun b => disc q (U b ω)) (𝓝[<] a) (𝓝 1) := by
      have hc' : Continuous (fun t : ℝ≥0∞ => disc q t) := Noba2021.Bridges.discountContinuous q hq
      have H' := hc'.continuousAt.tendsto.comp hU
      have hzero : disc q (0 : WithTop ℝ≥0)=1 := by simp [disc]
      rw [hzero] at H'
      exact H'
    exact ⟨hDisc.congr' (hOrder.mono fun _ h => (if_pos h).symm),
      tendsto_const_nhds.congr' (hOrder.mono fun _ h => (if_neg h.not_gt).symm)⟩
  have hBounds := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hG (b : ℝ) (ω : Ω) : ‖G b ω‖≤1 := by
    unfold G
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (hBounds _).1]
      exact (hBounds _).2
    · simp
  have hH (b : ℝ) (ω : Ω) : ‖H b ω‖≤1 := by
    unfold H
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (hBounds _).1]
      exact (hBounds _).2
    · simp
  constructor
  · have H' := tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝[<] a) (F:=G)
      (f:=fun _ : Ω => (1:ℝ)) (fun _ => 1)
      (Eventually.of_forall (fun i => (Noba2021.Bridges.exitPayoffIntegrable M q a i hq.le).1.aestronglyMeasurable))
      (Eventually.of_forall (fun i => Eventually.of_forall (hG i))) (integrable_const _) (hPath.mono fun _ h => h.1)
    change Tendsto (fun b => ∫ ω,G b ω ∂P) (𝓝[<] a) (𝓝 1)
    simpa only [integral_const,probReal_univ,one_smul] using H'
  · have H' := tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝[<] a) (F:=H)
      (f:=fun _ : Ω => (0:ℝ)) (fun _ => 1)
      (Eventually.of_forall (fun i => (Noba2021.Bridges.exitPayoffIntegrable M q a i hq.le).2.aestronglyMeasurable))
      (Eventually.of_forall (fun i => Eventually.of_forall (hH i))) (integrable_const _) (hPath.mono fun _ h => h.2)
    change Tendsto (fun b => ∫ ω,H b ω ∂P) (𝓝[<] a) (𝓝 0)
    simpa only [integral_zero] using H'
