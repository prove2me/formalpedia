-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_source_reverse_strict_law_from_splice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:22:49.544391+00:00
-- url     : https://prove2.me/submissions/7fb573b9-6918-4694-8c07-8a65417ad3a7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_df.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_occupation_tails_after_endpoint
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_f2.hex_42.Thm_Kyprianou_Ch10_LampertiRepair_actual_stopped_law_from_encoded_splice
import Theorems.hex_ec.hex_64.Thm_Kyprianou_Ch10_LampertiRepair_monotone_killed_law_transfers_rational_lower_bound
import Theorems.hex_da.hex_02.Thm_Kyprianou_Ch10_LampertiRepair_zero_splice_contradicts_monotone_path_support
import Theorems.hex_a0.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_actual_zero_or_cemetery_splice_has_strict_cut
import Theorems.hex_d7.hex_d9.Thm_Kyprianou_Ch10_LampertiRepair_actual_spliced_bad_marks_have_right_rational_witnesses
import Theorems.hex_3e.hex_25.Thm_Kyprianou_Ch10_LampertiRepair_strict_spliced_readout_is_original_reverse_mass
section
open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false
private theorem originalReadoutTerminalZero {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω)
    (hAbs : ∀ a b : Time, a ≤ b → Y.process a w = 0 → Y.process b w = 0)
    (t : Time) :
    let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
    let U := if a = ⊤ then 0 else Y.process a.toNNReal w
    lampertiReverse Y w t = if U = 0 ∨ U = ⊤ then none else some U.toReal := by
  let A := Clock.occupation Y.process w
  let a := Clock.inverse A (t : Mass)
  by_cases h : a = ⊤
  · simp [lampertiReverse,a,A,h]
  · have hA : A a.toNNReal ≤ (t : Mass) :=
      Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse
        Y.process w _ _ (by rw [ENNReal.coe_toNNReal h])
    have hn : Y.process a.toNNReal w ≠ 0 := by
      intro hz
      have hw : ∀ s ≥ a.toNNReal, Y.process s w = Y.process a.toNNReal w := by
        intro s hs
        rw [hAbs _ _ hs hz,hz]
      have hFlat := (Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint
        Y.process w a.toNNReal hw).1 hz
      have hBound (s : Time) : A s ≤ (t : Mass) := by
        by_cases hs : s ≤ a.toNNReal
        · exact (lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hs))).trans hA
        · exact (hFlat s (le_of_not_ge hs)).trans_le hA
      have he : {v : Mass | v ≠ ⊤ ∧ (t : Mass) < A v.toNNReal} = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ hv => hv.2.not_ge (hBound _)
      exact h (by change sInf {v : Mass | v ≠ ⊤ ∧ (t : Mass) < A v.toNNReal} = ⊤; rw [he,sInf_empty])
    change (if a = ⊤ then none else if Y.process a.toNNReal w = ⊤ then none
      else some (Y.process a.toNNReal w).toReal) =
      let u := if a = ⊤ then 0 else Y.process a.toNNReal w
      if u = 0 ∨ u = ⊤ then none else some u.toReal
    simp only [h,if_false,hn,false_or]
end

section
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
theorem solution {Ω ξ η Γ : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [MeasurableSpace η] [MeasurableSpace Γ]
    (Y : CSBPRaw Ω) (x : Time) (hx : 0 < x)
    (hAbs : ∀ᵐ w ∂Y.law x, ∀ a b : Time, a ≤ b →
      Y.process a w = 0 → Y.process b w = 0)
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (k : Time) (hK : Killing.HasExponentialKilling (X.law 0) ζ k)
    (D : Levy.PositiveJumpPaths η) (hD : Levy.HasLevyLaw D)
    (Q : Measure Γ) [IsProbabilityMeasure Q] (κ : Γ → Mass) (hκ : Measurable κ)
    (hReg : (¬ ∀ᵐ w ∂D.law (x : ℝ), Monotone (fun t => D.path t w)) →
      ∀ᵐ z ∂X.law 0, Levy.firstStrictNegative X.path z = 0)
    (V : Time → Ω → Mass) (L L₀ : Ω → Mass) (Z : Ω → Bool)
    (hV : Measurable (fun u : Time × Ω => V u.1 u.2))
    (hCl : ∀ w, L₀ w = if Z w then L w else ⊤)
    (hPre : ∀ w (t : Time), (t : Mass) < L w → V t w ≠ 0 ∧ V t w ≠ ⊤)
    (hPost : ∀ w (t : Time), L w ≤ (t : Mass) → V t w = if Z w then 0 else ⊤)
    (hVExact : ∀ᵐ w ∂Y.law x, ∀ t : Time,
      let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
      V t w = if a = ⊤ then 0 else Y.process a.toNNReal w) :
    let W (p : Ω × ξ) (t : Time) :=
      if L₀ p.1 < (t : Mass) then
        let d := t - (L₀ p.1).toNNReal
        encodeKilled (Killing.atLifetime X.path ζ d p.2)
      else
        if V t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((V t p.1).toReal,0)
    let G (p : η × Γ) (t : Time) := encodeKilled
      (Killing.atLifetime D.path (fun (_ : η) => κ p.2) t p.1)
    Measurable W →
    ((Y.law x).prod (X.law 0)).map W = ((D.law (x : ℝ)).prod Q).map G →
    (Y.law x).map (fun w t => encodeKilled (lampertiReverse Y w t)) =
      ((D.law (x : ℝ)).prod Q).map (fun p t => encodeKilled (Killing.atLifetime D.path
        (fun w => min (Levy.firstStrictNegative D.path w) (κ p.2)) t p.1)) := by
  classical
  let P := Y.law x
  let C := X.law 0
  let Q' := (D.law (x : ℝ)).prod Q
  letI : IsProbabilityMeasure P := Y.probability x
  letI : IsProbabilityMeasure C := X.probability 0
  letI := D.probability (x : ℝ)
  let W (p : Ω × ξ) (t : Time) := if L₀ p.1 < (t : Mass) then
      encodeKilled (Killing.atLifetime X.path ζ (t-(L₀ p.1).toNNReal) p.2)
    else if V t p.1 = ⊤ then ((0,1) : ℝ × ℝ) else ((V t p.1).toReal,0)
  let G (p : η × Γ) (t : Time) := encodeKilled (Killing.atLifetime D.path (fun (_ : η) => κ p.2) t p.1)
  let read (w : Ω) (t : Time) := encodeKilled (if V t w = 0 ∨ V t w = ⊤ then none else some (V t w).toReal)
  dsimp only
  intro hW hLaw
  have hRead : Measurable read := by
    apply measurable_pi_lambda
    intro t
    have H := hV.comp (measurable_const.prodMk measurable_id : Measurable (fun w : Ω => (t,w)))
    let E : Set Ω := {w | V t w = 0 ∨ V t w = ⊤}
    have hE : MeasurableSet E :=
      (H (measurableSet_singleton 0)).union (H (measurableSet_singleton ⊤))
    have ee : (fun w => read w t) =
        E.piecewise (fun _ => ((0,1) : ℝ × ℝ)) (fun w => ((V t w).toReal,0)) := by
      funext w
      by_cases h : w ∈ E
      · rw [piecewise_eq_of_mem E _ _ h]
        exact congrArg encodeKilled (if_pos h)
      · rw [piecewise_eq_of_notMem E _ _ h]
        exact congrArg encodeKilled (if_neg h)
    rw [ee]
    exact measurable_const.piecewise hE (H.ennreal_toReal.prodMk measurable_const)
  have hG : Measurable G := by
    apply measurable_pi_lambda
    intro t
    have e (p : η × Γ) : G p t = if (t : Mass) < κ p.2 then (D.path t p.1,0) else (0,1) := by
      by_cases h : (t : Mass) < κ p.2 <;> simp [G,Killing.atLifetime,encodeKilled,h]
    simp_rw [e]
    exact (((D.coordinate_measurable t).comp measurable_fst).prodMk measurable_const).piecewise
      (measurableSet_lt measurable_const (hκ.comp measurable_snd)) measurable_const
  have hX0 : ∀ᵐ z ∂C, X.path 0 z = 0 :=
    (mem_ae_iff_prob_eq_one ((X.coordinate_measurable 0) (measurableSet_singleton 0))).mpr (X.initial 0)
  have hζ0 : ∀ᵐ z ∂C, 0 < ζ z := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hζ)).mpr
    simpa using hK 0
  have hBefore (p : Ω × ξ) (t : Time) (ht : (t : Mass) < L p.1) :
      (W p t).2 = 0 ∧ 0 ≤ (W p t).1 := by
    have hl : (t : Mass) ≤ L₀ p.1 := by rw [hCl]; cases Z p.1 <;> simp [ht.le]
    simp [W,not_lt_of_ge hl,(hPre p.1 t ht).2,ENNReal.toReal_nonneg]
  have hCem (p : Ω × ξ) (hz : Z p.1 = false) (t : Time) (ht : L p.1 ≤ (t : Mass)) :
      W p t = (0,1) := by
    dsimp only [W]
    rw [hCl]
    simp [hz,hPost p.1 t ht]
  have hAtZero (p : Ω × ξ) (hz : Z p.1 = true) (hL : L p.1 ≠ ⊤) :
      W p (L p.1).toNNReal = (0,0) := by
    dsimp only [W]
    rw [hCl]
    simp [hz,ENNReal.coe_toNNReal hL,hPost p.1 _ (by rw [ENNReal.coe_toNNReal hL])]
  have hSp (p : Ω × ξ) (hz : Z p.1 = true) (t : Time) (ht : L p.1 < (t : Mass)) :
      W p t = if ((t - (L p.1).toNNReal : Time) : Mass) < ζ p.2
        then (X.path (t-(L p.1).toNNReal) p.2,0) else (0,1) := by
    dsimp only [W]
    rw [hCl]
    by_cases h : ((t-(L p.1).toNNReal : Time) : Mass) < ζ p.2 <;>
      simp only [hz,if_true,ht,if_pos,if_neg,if_false,h,Killing.atLifetime,encodeKilled]
  have hCut : ∀ᵐ p ∂(P.prod C),
      sInf {t : Mass | t ≠ ⊤ ∧ ((W p t.toNNReal).2 ≠ 0 ∨ (W p t.toNNReal).1 < 0)} = L p.1 := by
    let bad (p : Ω × ξ) (t : Mass) := (W p t.toNNReal).2 ≠ 0 ∨ (W p t.toNNReal).1 < 0
    have infTop (p : Ω × ξ) (hTop : L p.1 = ⊤) :
        sInf {t : Mass | t ≠ ⊤ ∧ bad p t} = L p.1 := by
      have he : {t : Mass | t ≠ ⊤ ∧ bad p t} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have h := hBefore p t.toNNReal (hTop.symm ▸ ENNReal.coe_lt_top)
        exact ht.2.elim (fun h' => h' h.1) (fun h' => h'.not_ge h.2)
      rw [he,sInf_empty,hTop]
    by_cases hMono : ∀ᵐ w ∂D.law (x : ℝ), Monotone (fun t => D.path t w)
    · have hInit : ∀ᵐ w ∂D.law (x : ℝ), D.path 0 w = (x : ℝ) :=
        (mem_ae_iff_prob_eq_one ((D.coordinate_measurable 0) (measurableSet_singleton _))).mpr (D.initial _)
      have hBoth : ∀ᵐ p ∂Q', D.path 0 p.1 = (x : ℝ) ∧ Monotone (fun t => D.path t p.1) :=
        Measure.quasiMeasurePreserving_fst.ae (hInit.and hMono)
      have hGe : G = fun p (t : Time) =>
          if (t : Mass) < κ p.2 then (D.path t p.1,0) else (0,1) := by
        funext p t
        by_cases h : (t : Mass) < κ p.2 <;> simp [G,Killing.atLifetime,encodeKilled,h]
      have hLower := Kyprianou.Ch10.LampertiRepair.monotone_killed_law_transfers_rational_lower_bound (P.prod C) Q' W hW
        (fun t (p : η × Γ) => D.path t p.1) (fun p => κ p.2) (x : ℝ)
        (hGe ▸ hG) (hGe ▸ hLaw) hBoth
      filter_upwards [hLower,Measure.quasiMeasurePreserving_snd.ae hX0,
        Measure.quasiMeasurePreserving_snd.ae hζ0] with p hp h0 hζ'
      cases hz : Z p.1
      · exact Kyprianou.Ch10.LampertiRepair.actual_zero_or_cemetery_splice_has_strict_cut (W p) (L p.1) false
          (fun t => X.path t p.2) (ζ p.2) (hBefore p)
          (fun hfin _ => hCem p hz _ (ENNReal.coe_toNNReal hfin).ge)
          (fun _ h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
      · have ht := Kyprianou.Ch10.LampertiRepair.zero_splice_contradicts_monotone_path_support (W p) (L p.1) (ζ p.2)
          (fun t => X.path t p.2) (x : ℝ) (NNReal.coe_pos.mpr hx) hζ' h0 (hX.1 p.2 0)
          (hSp p hz) hp
        exact infTop p ht
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hReg hMono),
        Measure.quasiMeasurePreserving_snd.ae hX0] with p hp h0
      exact Kyprianou.Ch10.LampertiRepair.actual_zero_or_cemetery_splice_has_strict_cut (W p) (L p.1) (Z p.1)
        (fun t => X.path t p.2) (ζ p.2) (hBefore p) (fun hfin hz => hCem p hz _ (ENNReal.coe_toNNReal hfin).ge)
        (fun _ => hSp p) (fun _ => ⟨h0,hp⟩)
  have hEq : ∀ᵐ p ∂(P.prod C),
      let l := sInf {t : Mass | t ≠ ⊤ ∧ ((W p t.toNNReal).2 ≠ 0 ∨ (W p t.toNNReal).1 < 0)}
      (∀ (t : Time) (a : Mass), ((W p t).2 ≠ 0 ∨ (W p t).1 < 0) → (t : Mass) < a →
        ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧
          ((W p (Real.toNNReal (q : ℝ))).2 ≠ 0 ∨ (W p (Real.toNNReal (q : ℝ))).1 < 0)) ∧
      ∀ t : Time, read p.1 t = if (t : Mass) < l then W p t else (0,1) := by
    filter_upwards [hCut] with p hp
    dsimp only
    rw [hp]
    refine ⟨Kyprianou.Ch10.LampertiRepair.actual_spliced_bad_marks_have_right_rational_witnesses (W p) (L p.1)
      (ζ p.2) (Z p.1) (fun t => X.path t p.2) (hX.1 p.2) (hBefore p)
      (hCem p) (hAtZero p) (hSp p),?_⟩
    intro t
    exact (Kyprianou.Ch10.LampertiRepair.strict_spliced_readout_is_original_reverse_mass (fun t => V t p.1) (L p.1)
      (L₀ p.1) (Z p.1) (fun t => X.path t p.2) (ζ p.2) (hCl p.1)
      (hPre p.1) (hPost p.1) t).symm
  have H := Kyprianou.Ch10.LampertiRepair.actual_stopped_law_from_encoded_splice (P.prod C) Q' W hW (read ∘ Prod.fst)
    (fun t (p : η × Γ) => D.path t p.1) (fun p => κ p.2)
    (fun p t => hD.1 p.1 t) hG hLaw hEq
  rw [← Measure.map_map hRead measurable_fst,Measure.map_fst_prod,measure_univ,one_smul] at H
  have hMatch : (fun w t => encodeKilled (lampertiReverse Y w t)) =ᵐ[P] read := by
    filter_upwards [hVExact,hAbs] with w hw ha
    funext t
    have h := originalReadoutTerminalZero Y w ha t
    change encodeKilled (lampertiReverse Y w t) =
      encodeKilled (if V t w = 0 ∨ V t w = ⊤ then none else some (V t w).toReal)
    rw [h,hw t]
  exact (Measure.map_congr hMatch).trans H
end
