-- Prove2me | solution 1 for Mata2024.Bridges.reserveExpectedIncrement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:41:11.627425+00:00
-- url     : https://prove2.me/submissions/9ec490ce-cf70-4d87-830f-da62b2be19f5

import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_f7.hex_2c.Thm_Mata2024_Bridges_levyIncrementGridMeanFromUnitMoment
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x : ℝ) (hq : 0 ≤ q) (π : Policy Ω)
    (hπ : Admissible M q x π) (s t : ℝ≥0) (hst : s ≤ t) :
    (∫ ω, |reserve M x π t ω - reserve M x π s ω| ∂P) ≤
      (∫ ω, |M.X (t-s) ω| ∂P) + ((∫ ω, π.L t ω ∂P)-(∫ ω, π.L s ω ∂P)) +
        ((∫ ω, π.R t ω ∂P)-(∫ ω, π.R s ω ∂P)) := by
  let X (ω : Ω) := M.X t ω - M.X s ω
  let L (ω : Ω) := π.L t ω - π.L s ω
  let R (ω : Ω) := π.R t ω - π.R s ω
  let U (ω : Ω) := reserve M x π t ω - reserve M x π s ω
  have E (ω : Ω) : U ω = X ω-L ω+R ω := by unfold U reserve X L R; ring
  have hI u := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment M hM q x hq π hπ u
  have hIL : Integrable L P := (hI t).1.sub (hI s).1
  have hIR : Integrable R P := (hI t).2.1.sub (hI s).2.1
  have hIX : Integrable X P :=
    (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM t).sub
      (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM s)
  have hIU : Integrable U P := (hI t).2.2.sub (hI s).2.2
  have hL : ∀ᵐ ω ∂P, 0 ≤ L ω := hπ.1.2.2.mono fun ω h => sub_nonneg.mpr (h.1 hst)
  have hR : ∀ᵐ ω ∂P, 0 ≤ R ω := hπ.1.2.2.mono fun ω h => sub_nonneg.mpr (h.2.1 hst)
  have h := integral_mono_ae hIU.abs ((hIX.abs.add hIL).add hIR) (by
    filter_upwards [hL,hR] with ω hl hr
    change |U ω| ≤ |X ω|+L ω+R ω
    rw [E]
    calc
      _ ≤ |X ω-L ω|+|R ω| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg hr]
        exact add_le_add_left ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg hl])) _)
  change (∫ ω,|U ω| ∂P) ≤ (∫ ω,((fun a => |X a|)+L) ω+R ω ∂P) at h
  rw [integral_add (hIX.abs.add hIL) hIR] at h
  change (∫ ω,|U ω| ∂P) ≤ (∫ ω,|X ω|+L ω ∂P)+(∫ ω,R ω ∂P) at h
  rw [integral_add hIX.abs hIL] at h
  have hEq : (∫ ω, |X ω| ∂P) = ∫ ω, |M.X (t-s) ω| ∂P := by
    have H := (Mata2024.Bridges.levyIncrementGridMeanFromUnitMoment M hM).1 s (t-s)
    rw [add_tsub_cancel_of_le hst] at H
    change P.map X = P.map (M.X (t-s)) at H
    calc
      _ = ∫ z : ℝ,|z| ∂(P.map X) := (integral_map hIX.aemeasurable measurable_abs.aestronglyMeasurable).symm
      _ = ∫ z : ℝ,|z| ∂(P.map (M.X (t-s))) := by rw [H]
      _ = _ := integral_map (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM (t-s)).aemeasurable
        measurable_abs.aestronglyMeasurable
  rw [hEq] at h
  unfold L R at h
  rw [integral_sub (hI t).1 (hI s).1,integral_sub (hI t).2.1 (hI s).2.1] at h
  exact h
