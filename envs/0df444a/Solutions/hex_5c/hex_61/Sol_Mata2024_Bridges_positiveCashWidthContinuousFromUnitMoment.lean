-- Prove2me | solution 1 for Mata2024.Bridges.positiveCashWidthContinuousFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:07:15.335805+00:00
-- url     : https://prove2.me/submissions/4eb6ff92-c8e2-478e-91cb-92fccabf4973

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2c.hex_1d.Thm_Noba2021_Bridges_nestedWidthEnvelopes
import Theorems.hex_8c.hex_d6.Thm_Noba2021_Bridges_nestedBarrierCashOrder
import Theorems.hex_c6.hex_df.Thm_Noba2021_Bridges_nestedBarrierCashGapLimit
import Theorems.hex_0e.hex_ca.Thm_Mata2024_Bridges_positiveCashSequenceFromUnitMoment
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q : ℝ) (hq : 0 < q) (x : ℝ) :
    ContinuousOn (VL M q x) (Ioi 0) ∧ ContinuousOn (VR M q x) (Ioi 0) := by
  have H (w : ℝ) (hw : 0 < w) (z : ℕ → ℝ) (hz : Tendsto z atTop (𝓝 w)) :
      Tendsto (fun n => VL M q x (z n)) atTop (𝓝 (VL M q x w)) ∧
        Tendsto (fun n => VR M q x (z n)) atTop (𝓝 (VR M q x w)) := by
    let s (n : ℕ) := max (w/2) (z n)
    have hsz : s =ᶠ[atTop] z := by
      filter_upwards [hz.eventually (Ioi_mem_nhds (show w/2 < w by linarith))] with n hn
      exact max_eq_right (mem_Ioi.mp hn).le
    have hs : Tendsto s atTop (𝓝 w) := hz.congr' hsz.symm
    obtain ⟨a,b,haM,hbM,hwab,hgap⟩ :=
      Noba2021.Bridges.nestedWidthEnvelopes w hw s hs (fun _ => le_max_left _ _)
    have ha (n : ℕ) : 0 < a n := (half_pos hw).trans_le (hwab n).1
    have hc₁ := ae_all_iff.mpr fun n => Noba2021.Bridges.nestedBarrierCashOrder P F M (a n) (s n) x
      (Or.inl (ha n)) (hwab n).2.2.1
    have hc₂ := ae_all_iff.mpr fun n => Noba2021.Bridges.nestedBarrierCashOrder P F M (s n) (b n) x
      (Or.inl ((half_pos hw).trans_le (le_max_left _ _))) (hwab n).2.2.2.2
    have hw₁ := ae_all_iff.mpr fun n => Noba2021.Bridges.nestedBarrierCashOrder P F M (a n) w x
      (Or.inl (ha n)) (hwab n).2.1
    have hw₂ := ae_all_iff.mpr fun n => Noba2021.Bridges.nestedBarrierCashOrder P F M w (b n) x
      (Or.inl hw) (hwab n).2.2.2.1
    have h := Noba2021.Bridges.nestedBarrierCashGapLimit P F M x a b ha
      (fun n => (hwab n).2.1.trans (hwab n).2.2.2.1) haM hbM hgap
    have hLIM : ∀ᵐ ω ∂P, ∀ t,
        Tendsto (fun n => (barrier M (s n) x).L t ω) atTop (𝓝 ((barrier M w x).L t ω)) ∧
        Tendsto (fun n => (barrier M (s n) x).R t ω) atTop (𝓝 ((barrier M w x).R t ω)) := by
      filter_upwards [hc₁,hc₂,hw₁,hw₂,h] with ω hs₁ hs₂ h₁ h₂ hg
      intro t
      let l (p : ℝ) := (barrier M p x).L t ω
      let r (p : ℝ) := (barrier M p x).R t ω
      have hl : Tendsto (fun n => l (s n)-l w) atTop (𝓝 0) := by
        apply squeeze_zero_norm' (f := fun n => l (s n)-l w) ?_ (hg t).1
        exact Eventually.of_forall (fun n => by
          rw [Real.norm_eq_abs,abs_le]
          exact ⟨by linarith [((hs₂ n).2.2 t).1,((h₁ n).2.2 t).1],
            by linarith [((hs₁ n).2.2 t).1,((h₂ n).2.2 t).1]⟩)
      have hr : Tendsto (fun n => r (s n)-r w) atTop (𝓝 0) := by
        apply squeeze_zero_norm' (f := fun n => r (s n)-r w) ?_ (hg t).2
        exact Eventually.of_forall (fun n => by
          rw [Real.norm_eq_abs,abs_le]
          exact ⟨by linarith [((hs₂ n).2.2 t).2.1,((h₁ n).2.2 t).2.1],
            by linarith [((hs₁ n).2.2 t).2.1,((h₂ n).2.2 t).2.1]⟩)
      exact ⟨by simpa only [sub_add_cancel,zero_add] using hl.add (tendsto_const_nhds (x := l w)),
        by simpa only [sub_add_cancel,zero_add] using hr.add (tendsto_const_nhds (x := r w))⟩
    obtain ⟨hL,hR⟩ := Mata2024.Bridges.positiveCashSequenceFromUnitMoment P F M hM q hq x w (w/2)
      hw (half_pos hw) s (fun _ => le_max_left _ _) hLIM
    exact ⟨hL.congr' (hsz.mono (fun _ hh => congrArg (VL M q x) hh)),
      hR.congr' (hsz.mono (fun _ hh => congrArg (VR M q x) hh))⟩
  constructor
  · intro w hw
    have hc : ContinuousAt (VL M q x) w := by
      change Tendsto (VL M q x) (𝓝 w) (𝓝 (VL M q x w))
      apply tendsto_iff_seq_tendsto.mpr
      intro z hz
      exact (H w hw z hz).1
    exact hc.continuousWithinAt
  · intro w hw
    have hc : ContinuousAt (VR M q x) w := by
      change Tendsto (VR M q x) (𝓝 w) (𝓝 (VR M q x w))
      apply tendsto_iff_seq_tendsto.mpr
      intro z hz
      exact (H w hw z hz).2
    exact hc.continuousWithinAt
