-- Prove2me | solution 1 for Mata2024.candidate_properties
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:40:18.829403+00:00
-- url     : https://prove2.me/submissions/cdb1e8f5-1d68-467c-8b4e-e28ce45fcd19
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bf.hex_11.Thm_Mata2024_lemma2_2
import Theorems.hex_df.hex_e8.Thm_Mata2024_lemma2_3
import Theorems.hex_3d.hex_20.Thm_Mata2024_Bridges_strictThreshold
import Theorems.hex_7a.hex_4e.Thm_Mata2024_Bridges_gAtRegularOrigin
import Theorems.hex_94.hex_fd.Thm_Mata2024_Bridges_downRegularDrawdownOrigin
import Theorems.hex_b1.hex_aa.Thm_Mata2024_Bridges_drawdownOriginRegularityClassification
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) :
  let b := candidate M (q+r) r β w;
    ({a : ℝ | 0 ≤ a ∧ g M (q+r) r β w a < 1}).Nonempty ∧
    0 ≤ b ∧ Eligible M b ∧
    (∀ a ≥ 0, a < b → 1 ≤ g M (q+r) r β w a) ∧
    (∀ a ≥ b, g M (q+r) r β w a ≤ 1) ∧
    (downRegular M → 0 < b ∧ g M (q+r) r β w b = 1) ∧
    (b = 0 → BV M ∧ 0 ≤ adjustedDrift M ∧ M.ν (Iio 0) < ⊤) := by
  dsimp only
  let G := g M (q+r) r β w
  obtain ⟨hM',l,hl₀,hl₁,hl,hT⟩ := Mata2024.lemma2_2 P F M hM q r β hq hr hβ w hw
  obtain ⟨hR,hC⟩ := Mata2024.lemma2_3 P F M hM q r β hq hr hβ w hw
  have ha : 0 < q+r := add_pos hq hr
  have hL : r/(q+r)*l < 1 := by
    have H := (lt_div_iff₀ hr).mp hl₁
    rw [div_mul_eq_mul_div]
    exact (div_lt_one ha).mpr (by linarith)
  obtain ⟨hne,hp,hBelow,hAbove,hStrict,hExact⟩ :=
    Mata2024.Bridges.strictThreshold G hM' hR _ hL hT
  have hZero : candidate M (q+r) r β w = 0 →
      BV M ∧ 0 ≤ adjustedDrift M ∧ M.ν (Iio 0) < ⊤ := by
    intro hz
    by_contra hn
    have h0 := Mata2024.Bridges.drawdownOriginRegularityClassification M hM hn
    have eq := Mata2024.Bridges.gAtRegularOrigin M (q+r) r β w h0
    have hs := hStrict (show 1 < G 0 by simpa only [G,eq] using hβ)
    change 0 < candidate M (q+r) r β w at hs
    linarith
  have he : Eligible M (candidate M (q+r) r β w) := by
    rcases hp.eq_or_lt with he|hl
    · exact Or.inr ⟨he.symm,(hZero he.symm).1⟩
    · exact Or.inl hl
  refine ⟨hne,hp,he,hBelow,hAbove,?_,hZero⟩
  intro hd
  apply hExact (hC hd)
  have eq := Mata2024.Bridges.gAtRegularOrigin M (q+r) r β w
    (Mata2024.Bridges.downRegularDrawdownOrigin M hd)
  simpa only [G,eq] using hβ
