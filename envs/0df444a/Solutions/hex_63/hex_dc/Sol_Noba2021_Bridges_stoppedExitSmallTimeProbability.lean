-- Prove2me | solution 1 for Noba2021.Bridges.stoppedExitSmallTimeProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:35:17.173033+00:00
-- url     : https://prove2.me/submissions/5f5b5cae-b268-44ae-afc3-b28af2a699d4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_30.hex_ff.Thm_Noba2021_Bridges_stoppedRemainingIncrementLaw
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (t : ℝ≥0) (r : ℝ) (C : ℝ≥0∞)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|)
    (hTail : ∀ u≤t, P {ω | r/2≤|M.X u ω|} ≤ (t:ℝ≥0∞)*C) :
    P {ω | τ ω < (t:WithTop ℝ≥0)} ≤ 2*((t:ℝ≥0∞)*C) := by
  let A := {ω | τ ω < (t:WithTop ℝ≥0)}
  let B := {ω | r/2 ≤ |M.X t ω|}
  let s (ω : Ω) := (τ ω).untopD 0
  let g : ℝ → ℝ≥0∞ := {z : ℝ | r/2≤|z|}.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator (measurableSet_le measurable_const measurable_abs)
  have hτm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hAm : MeasurableSet A := measurableSet_lt hτm measurable_const
  have hBm : MeasurableSet B := measurableSet_le measurable_const ((M.adapted t).mono (F.le t) le_rfl).abs
  have hgL (u : ℝ≥0) : (∫⁻ ω, g (M.X u ω) ∂P) = P {ω | r/2≤|M.X u ω|} := by
    let Bᵤ := {ω | r/2≤|M.X u ω|}
    have hm : MeasurableSet Bᵤ := measurableSet_le measurable_const ((M.adapted u).mono (F.le u) le_rfl).abs
    have H : (fun ω => g (M.X u ω)) = Bᵤ.indicator (fun _ => 1) := by
      funext ω; classical
      by_cases h : ω∈Bᵤ <;> simp [g,Bᵤ,show (r/2≤|M.X u ω|) ↔ ω∈Bᵤ from Iff.rfl,h]
    rw [H,lintegral_indicator hm,lintegral_const,Measure.restrict_apply_univ,one_mul]
  have hC : ∀ᵐ ω ∂P.restrict A, r≤|M.X (s ω) ω| := by
    filter_upwards [hContact.filter_mono (ae_mono (Measure.restrict_le_self (s:=A))),ae_restrict_mem hAm] with ω ho hω
    cases hh : τ ω with
    | top =>
      have H : τ ω < (t:WithTop ℝ≥0) := hω
      rw [hh] at H
      exact (not_top_lt H).elim
    | coe u => simpa only [s,hh,WithTop.untopD_coe] using ho u hh
  have H := Noba2021.Bridges.stoppedRemainingIncrementLaw M τ hτ t g hg
  change (∫⁻ ω in A, g (M.X t ω-M.X (s ω) ω) ∂P)=
    ∫⁻ ω in A, ∫⁻ u, g (M.X (t-s ω) u) ∂P ∂P at H
  have hI : (∫⁻ ω in A, g (M.X t ω-M.X (s ω) ω) ∂P) ≤ (t:ℝ≥0∞)*C := by
    rw [H]
    have hb : ∀ᵐ ω ∂P.restrict A,
        (∫⁻ u, g (M.X (t-s ω) u) ∂P) ≤ (t:ℝ≥0∞)*C :=
      Eventually.of_forall (fun ω => (hgL (t-s ω)).trans_le (hTail _ tsub_le_self))
    refine (lintegral_mono_ae hb).trans ?_
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact mul_le_of_le_one_right' (prob_le_one)
  have hA : P A ≤ P B+∫⁻ ω in A, g (M.X t ω-M.X (s ω) ω) ∂P := by
    have hb : ∀ᵐ ω ∂P.restrict A,
        (1:ℝ≥0∞) ≤ B.indicator (fun _ => 1) ω+g (M.X t ω-M.X (s ω) ω) := by
      filter_upwards [hC] with ω ho
      by_cases hw : ω∈B
      · rw [indicator_of_mem hw]
        exact le_self_add
      · have hb : |M.X t ω|<r/2 := lt_of_not_ge hw
        have H' := abs_add_le (M.X (s ω) ω-M.X t ω) (M.X t ω)
        rw [sub_add_cancel,abs_sub_comm (M.X (s ω) ω) (M.X t ω)] at H' 
        have hd : r/2 ≤ |M.X t ω-M.X (s ω) ω| := by linarith
        have H₀ : g (M.X t ω-M.X (s ω) ω)=1 := indicator_of_mem (show M.X t ω-M.X (s ω) ω ∈ {z : ℝ | r/2≤|z|} from hd) _
        rw [indicator_of_notMem hw,H₀,zero_add]
    have hd := lintegral_add_left (show Measurable (B.indicator (fun _ : Ω => (1:ℝ≥0∞))) from measurable_const.indicator hBm)
      (fun ω => g (M.X t ω-M.X (s ω) ω)) (μ := P.restrict A)
    have hb' := lintegral_mono_ae hb
    rw [lintegral_const,Measure.restrict_apply_univ,one_mul,hd] at hb'
    refine hb'.trans ?_
    apply add_le_add_left
    rw [lintegral_indicator hBm,lintegral_const,Measure.restrict_apply_univ,one_mul]
    exact Measure.restrict_le_self B
  exact hA.trans ((add_le_add (hTail t le_rfl) hI).trans_eq (by rw [two_mul]))
