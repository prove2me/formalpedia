-- Prove2me | solution 1 for Noba2021.Bridges.ubvExitTransformsContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:44:29.218755+00:00
-- url     : https://prove2.me/submissions/6485572f-745e-41e6-82fe-adca9114cfc8

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_3b.hex_42.Thm_Noba2021_Bridges_ubvLevyPassageLevelContinuity
import Theorems.hex_eb.hex_25.Thm_Noba2021_Bridges_competingDiscountConvergence
import Theorems.hex_23.hex_13.Thm_Noba2021_Bridges_exitPayoffIntegrable
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) (hB : ¬ BV M) :
    ContinuousOn (phiUp M q a) (Icc 0 a) ∧ ContinuousOn (phiDown M q a) (Icc 0 a) := by
  let W (b : ℝ) (t : ℝ≥0) (ω : Ω) := b+M.X t ω
  let U (b : ℝ) (ω : Ω) : ℝ≥0∞ := firstAbove (W b) a ω
  let D (b : ℝ) (ω : Ω) : ℝ≥0∞ := firstBelow (W b) 0 ω
  let G (b : ℝ) (ω : Ω) := if U b ω < D b ω then disc q (U b ω) else 0
  let H (b : ℝ) (ω : Ω) := if D b ω < U b ω then disc q (D b ω) else 0
  have E₁ (x : ℝ) (ω : Ω) : U x ω = firstAbove M.X (a-x) ω := by
    unfold U firstAbove W
    congr 1
    ext t
    simp only [mem_setOf_eq,sub_lt_iff_lt_add,add_comm]
  have E₂ (x : ℝ) (ω : Ω) : D x ω = firstAbove (fun t w => -M.X t w) x ω := by
    unfold D firstBelow firstAbove W
    congr 1
    ext t
    simp only [mem_setOf_eq,lt_neg]
    constructor
    · rintro ⟨s,hs,hh,rfl⟩
      exact ⟨s,hs,by linarith,rfl⟩
    · rintro ⟨s,hs,hh,rfl⟩
      exact ⟨s,hs,by linarith,rfl⟩
  have C (x : ℝ) (hx : x ∈ Icc 0 a) :
      ∀ᵐ ω ∂P, Tendsto (fun b => G b ω) (𝓝 x) (𝓝 (G x ω)) ∧
        Tendsto (fun b => H b ω) (𝓝 x) (𝓝 (H x ω)) := by
    filter_upwards [M.levy.cadlag_ae,Noba2021.Bridges.ubvLevyPassageLevelContinuity M hB (a-x),
      Noba2021.Bridges.ubvLevyPassageLevelContinuity M hB x] with ω hr h₁ h₂
    have hu : ContinuousAt (fun b => U b ω) x := by
      simp_rw [E₁]
      exact h₁.1.comp (continuousAt_const.sub continuousAt_id)
    have hd : ContinuousAt (fun b => D b ω) x := by
      simp_rw [E₂]
      exact h₂.2
    have h0 : W x 0 ω ∈ Icc 0 a := by
      simpa only [W,M.levy.start_zero,add_zero] using hx
    have hR (t : ℝ≥0) : ContinuousWithinAt (fun s => W x s ω) (Ici t) t :=
      continuousWithinAt_const.add (hr t).1
    obtain ⟨_,_,_,htie⟩ := Noba2021.Bridges.bandExitClassification (fun s => W x s ω) a ha h0 hR
    have ht (he : U x ω = D x ω) : U x ω = ⊤ := by
      rcases htie with ⟨h,_⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩
      · exact h
      · exact False.elim (h.ne he)
      · exact False.elim (h.ne he.symm)
    exact ⟨Noba2021.Bridges.competingDiscountConvergence (𝓝 x) q hq (fun b => U b ω)
        (fun b => D b ω) _ _ hu.tendsto hd.tendsto ht,
      Noba2021.Bridges.competingDiscountConvergence (𝓝 x) q hq (fun b => D b ω)
        (fun b => U b ω) _ _ hd.tendsto hu.tendsto (fun h => h ▸ ht h.symm)⟩
  have dh := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1
  have hG (b : ℝ) (ω : Ω) : ‖G b ω‖ ≤ 1 := by
    unfold G
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (dh _).1]
      exact (dh _).2
    · simp
  have hH (b : ℝ) (ω : Ω) : ‖H b ω‖ ≤ 1 := by
    unfold H
    split_ifs
    · rw [Real.norm_eq_abs,abs_of_nonneg (dh _).1]
      exact (dh _).2
    · simp
  constructor
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    change Tendsto (fun b => ∫ ω, G b ω ∂P) (𝓝 x) (𝓝 (∫ ω, G x ω ∂P))
    exact tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝 x) (F:=G) (f:=G x)
      (fun _ => 1)
      (Eventually.of_forall (fun i => (Noba2021.Bridges.exitPayoffIntegrable M q a i hq.le).1.aestronglyMeasurable))
      (Eventually.of_forall (fun i => Eventually.of_forall (hG i))) (integrable_const _) ((C x hx).mono fun _ hw => hw.1)
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    change Tendsto (fun b => ∫ ω, H b ω ∂P) (𝓝 x) (𝓝 (∫ ω, H x ω ∂P))
    exact tendsto_integral_filter_of_dominated_convergence (μ:=P) (l:=𝓝 x) (F:=H) (f:=H x)
      (fun _ => 1)
      (Eventually.of_forall (fun i => (Noba2021.Bridges.exitPayoffIntegrable M q a i hq.le).2.aestronglyMeasurable))
      (Eventually.of_forall (fun i => Eventually.of_forall (hH i))) (integrable_const _) ((C x hx).mono fun _ hw => hw.2)
