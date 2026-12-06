-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.noAtomOfExpSupIffRegularAbove
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T05:52:31.261479+00:00
-- url     : https://prove2.me/submissions/cc1fdb59-dd1f-4b12-a77e-8729600c1f16

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal

private theorem earlyClockNonzero {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (e : E → WithTop ℝ≥0) (q : ℝ)
    (hq : 0 < q) (t : ℝ≥0) (ht : 0 < t)
    (htail : ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ)))) :
    ν {u | e u ≤ (t : WithTop ℝ≥0)} ≠ 0 := by
  intro hz
  have hUnion : {u | e u ≤ (t : WithTop ℝ≥0)} ∪
      {u | (t : WithTop ℝ≥0) < e u} = Set.univ := by
    ext u
    exact iff_true_intro (le_or_gt (e u) (t : WithTop ℝ≥0))
  have hle := measure_union_le (μ := ν)
    {u | e u ≤ (t : WithTop ℝ≥0)} {u | (t : WithTop ℝ≥0) < e u}
  rw [hUnion, measure_univ, hz, zero_add, htail] at hle
  have hlt : ENNReal.ofReal (Real.exp (-q * (t : ℝ))) < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
    simpa using mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) (NNReal.coe_pos.mpr ht)
  exact (not_lt_of_ge hle) hlt

/-- For an almost surely measurable exponential-horizon maximum, no atom at
zero is equivalent to immediate visits to the strictly positive half-line.
The exponential clock need only have the outer survival law. -/
theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0) (q : ℝ) (hq : 0 < q)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (hBdd : ∀ᵐ w ∂P, ∀ t : ℝ≥0, BddAbove ((fun s => X s w) '' Iic t))
    (hfinite : ν {u | e u = ⊤} = 0)
    (hTail : ∀ t : ℝ≥0, ν {u | (t : WithTop ℝ≥0) < e u} =
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))))
    (Y : Ω × E → ℝ) (hYdef : ∀ p, Y p = sSup ((fun s => X s p.1) ''
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e p.2}))
    (hY : AEMeasurable Y (P.prod ν)) :
    (P.prod ν) {p | Y p = 0} = 0 ↔
      ∀ᵐ w ∂P, ∀ ε : ℝ≥0, 0 < ε →
        ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ 0 < X t w := by
  constructor
  · intro h
    have hsections := Measure.measure_ae_null_of_prod_null h
    filter_upwards [hsections, h0] with w hw hzero
    intro ε hε
    by_contra! hno
    let r := ε / 2
    have hr : 0 < r := half_pos hε
    have hrε : r < ε := half_lt_self hε
    have hsub : {u | e u ≤ (r : WithTop ℝ≥0)} ⊆ Prod.mk w ⁻¹' {p | Y p = 0} := by
      intro u hu
      change Y (w,u) = 0
      rw [hYdef]
      let S := (fun s : ℝ≥0 => X s w) '' {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ e u}
      change sSup S = 0
      have hmem : 0 ∈ S := ⟨0, (show (0 : WithTop ℝ≥0) ≤ e u from bot_le), hzero⟩
      have hbound (y : ℝ) (hy : y ∈ S) : y ≤ 0 := by
        rcases hy with ⟨s, hs, rfl⟩
        have hsle : s ≤ r := WithTop.coe_le_coe.mp (le_trans hs hu)
        by_cases hs0 : s = 0
        · simpa [hs0, hzero]
        · exact hno s (bot_lt_iff_ne_bot.mpr hs0) (hsle.trans_lt hrε)
      exact le_antisymm (csSup_le ⟨0, hmem⟩ hbound) (le_csSup ⟨0, hbound⟩ hmem)
    exact earlyClockNonzero ν e q hq r hr (hTail r) (measure_mono_null hsub hw)
  · intro h
    let Z := hY.mk Y
    have hZm : Measurable Z := hY.measurable_mk
    have heq : (P.prod ν) {p | Y p = 0} = (P.prod ν) {p | Z p = 0} := by
      apply measure_congr
      filter_upwards [hY.ae_eq_mk] with p hp
      change (Y p = 0) = (Z p = 0)
      rw [hp]
    rw [heq]
    apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun hZm measurable_const)
    filter_upwards [h, hBdd, Measure.ae_ae_of_ae_prod hY.ae_eq_mk] with w hw hb he
    let H : Set E := {u | 0 < Z (w,u)}
    have hHm : MeasurableSet H := measurableSet_lt measurable_const
      (hZm.comp measurable_prodMk_left)
    have h0full : ν {u | (0 : WithTop ℝ≥0) < e u} = 1 := by simpa using hTail 0
    have hmeasure : ν (({u | e u = ⊤} ∪ {u | Y (w,u) ≠ Z (w,u)}) : Set E) = 0 := by
      have he0 : ν {u | Y (w,u) ≠ Z (w,u)} = 0 := ae_iff.mp he
      exact le_antisymm ((measure_union_le _ _).trans (by simp [hfinite, he0])) zero_le
    have hsub : {u | (0 : WithTop ℝ≥0) < e u} ⊆
        H ∪ ({u | e u = ⊤} ∪ {u | Y (w,u) ≠ Z (w,u)}) := by
      intro u hu
      by_cases htop : e u = ⊤
      · exact Or.inr (Or.inl htop)
      by_cases hrep : Y (w,u) = Z (w,u)
      · left
        rcases he' : e u with _ | t
        · exact (htop he').elim
        · change (0 : WithTop ℝ≥0) < e u at hu
          rw [he'] at hu
          have ht : 0 < t := WithTop.coe_lt_coe.mp hu
          obtain ⟨s, hs0, hst, hxs⟩ := hw t ht
          change 0 < Z (w,u)
          rw [← hrep, hYdef, he']
          have hpath : {v : ℝ≥0 | (v : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Iic t := by
            ext v
            exact WithTop.coe_le_coe
          change 0 < sSup ((fun s : ℝ≥0 => X s w) ''
            {v : ℝ≥0 | (v : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)})
          rw [hpath]
          exact hxs.trans_le (le_csSup (hb t) ⟨s, hst.le, rfl⟩)
      · exact Or.inr (Or.inr hrep)
    have hfull : ν H = 1 := by
      apply le_antisymm prob_le_one
      rw [← h0full]
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hmeasure]))
    have hc : ν Hᶜ = 0 := by
      have hsum := prob_add_prob_compl (μ := ν) hHm
      rw [hfull] at hsum
      exact (ENNReal.add_right_inj (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).mp
        (hsum.trans (add_zero (1 : ℝ≥0∞)).symm)
    exact measure_mono_null (fun u hu => by
      change Z (w,u) = 0 at hu
      change ¬ 0 < Z (w,u)
      simp [hu]) hc
