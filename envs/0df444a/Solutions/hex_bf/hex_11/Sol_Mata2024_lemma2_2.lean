-- Prove2me | solution 1 for Mata2024.lemma2_2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:20:45.327118+00:00
-- url     : https://prove2.me/submissions/3158e554-38b2-4511-95e7-03998af773f7

import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Theorems.hex_02.hex_a8.Thm_Mata2024_Bridges_drawdownPotentialLimit
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  AntitoneOn (g M (q+r) r β w) (Ici 0) ∧
    ∃ l : ℝ, 0 ≤ l ∧ l < (q+r)/r ∧ Tendsto (rightSlope w) atTop (𝓝 l) ∧
      Tendsto (g M (q+r) r β w) atTop (𝓝 (r/(q+r)*l)) := by
  let a := q+r
  let C := β*a/r
  have ha : 0 < a := add_pos hq hr
  obtain ⟨_,hs,hc,_,_,_,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hw.2.2.1 hw.2.2.2.1
  obtain ⟨l,hl₀,hl₁,hl⟩ := hw.2.2.2.2.2
  let f (z : ℝ) := β*a-r*rightSlope w (max 0 z)
  have hMon : Monotone f := by
    intro x y hxy
    have H := max_le_max_left 0 hxy
    have H' : rightSlope w (max 0 y) ≤ rightSlope w (max 0 x) := by
      rcases H.eq_or_lt with he | h
      · exact (congrArg (rightSlope w) he).ge
      · exact (hc _ (le_max_left 0 x) _ h).1.trans (hc _ (le_max_left 0 x) _ h).2
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left H' hr.le) _
  have hB (x : ℝ) : 0 ≤ f x ∧ f x ≤ β*a := by
    obtain ⟨h0,h1⟩ := hs (max 0 x) (le_max_left _ _)
    have hR : r*rightSlope w (max 0 x) ≤ β*a := by
      rw [mul_comm]
      exact (le_div_iff₀ hr).mp h1
    dsimp [f]
    exact ⟨sub_nonneg.mpr hR,sub_le_self _ (mul_nonneg hr.le h0)⟩
  have hF : Tendsto f atTop (𝓝 (β*a-r*l)) := by
    have H : Tendsto (fun z => rightSlope w (max 0 z)) atTop (𝓝 l) := by
      refine hl.congr' ?_
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      rw [max_eq_right hx]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul H)
  have H := Mata2024.Bridges.drawdownPotentialLimit M a (β*a) (β*a-r*l) ha f hMon.measurable hB hMon hF
  have hEq (b : ℝ) (hb : 0 ≤ b) : g M a r β w b = β-Hres M a b f b := by
    unfold g
    congr 1
    unfold Hres occupation
    congr 1
    funext ω
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    dsimp only
    split_ifs with h
    · have hNon : 0 ≤ upper M b b t.toNNReal ω := by
        by_contra! hneg
        have hle : strictBelow (upper M b b) 0 ω ≤ ((t.toNNReal : ℝ≥0):WithTop ℝ≥0) := by
          apply sInf_le
          exact ⟨t.toNNReal,hneg,rfl⟩
        exact h.not_ge hle
      dsimp [f]
      rw [max_eq_right hNon]
    · rfl
  refine ⟨?_,l,hl₀,hl₁,hl,?_⟩
  · intro x hx y hy hxy
    change g M a r β w y ≤ g M a r β w x
    rw [hEq x hx,hEq y hy]
    exact sub_le_sub_left (H.1 hx hy hxy) _
  · have Ht : Tendsto (fun b => β-Hres M a b f b) atTop (𝓝 (β-(β*a-r*l)/a)) :=
      tendsto_const_nhds.sub H.2
    have E : β-(β*a-r*l)/a = (r/a)*l := by field_simp [ha.ne']; ring
    rw [E] at Ht
    refine Ht.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
    exact (hEq b hb).symm
