-- Prove2me | solution 1 for Noba2021.Bridges.section6FromPositiveFiniteSide
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T23:24:31.035329+00:00
-- url     : https://prove2.me/submissions/252c3df2-1bf4-4d12-912c-1586e0f1d5ba

import Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
import Theorems.hex_7a.hex_1e.Thm_Noba2021_Bridges_dualExitTransform
import Theorems.hex_56.hex_ab.Thm_Noba2021_Bridges_exitRegularFromC1
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0<q) (hbv : ¬ BV M)
    (hfinite : M.ν (Ioi 0)<⊤ ∨ M.ν (Iio 0)<⊤)
    (hPos : ∀ N : Model P F, Base N → ¬ BV N → N.ν (Ioi 0)<⊤ →
      ∀ a>0, ContDiffOn ℝ 1 (phiUp N q a) (Ioo 0 a) ∧
        ContDiffOn ℝ 1 (phiDown N q a) (Ioo 0 a)) :
    ∀ a>0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
      ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) ∧ ExitRegular M q := by
  have hC1 : ∀ a>0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
      ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by
    intro a ha
    rcases hfinite with hfin | hfin
    · exact hPos M hM hbv hfin a ha
    · obtain ⟨N, hX, -, -, hν, hBV, hBase⟩ :=
        Noba2021.Bridges.reflectedNobaModel M
      have hBaseN : Base N := hBase hM
      have hbvN : ¬ BV N := fun h => hbv (hBV.mp h)
      have hfinN : N.ν (Ioi 0) < ⊤ := by
        rw [hν, Measure.map_apply (by fun_prop) measurableSet_Ioi]
        have hpre : (fun z : ℝ => -z) ⁻¹' (Ioi 0) = Iio 0 := by
          ext z
          simp
        rw [hpre]
        exact hfin
      have hCN := hPos N hBaseN hbvN hfinN a ha
      have hmap : MapsTo (fun x : ℝ => a - x) (Ioo 0 a) (Ioo 0 a) := by
        intro x hx
        rw [mem_Ioo] at hx ⊢
        constructor <;> linarith
      have haffine : ContDiffOn ℝ 1 (fun x : ℝ => a - x) (Ioo 0 a) :=
        (contDiff_const.sub contDiff_id).contDiffOn
      constructor
      · have hfun : phiUp M q a = (phiDown N q a) ∘ (fun x : ℝ => a - x) := by
          funext x
          simp only [Function.comp_apply]
          exact (Noba2021.Bridges.dualExitTransform M N hX q a x).2.symm
        rw [hfun]
        exact hCN.2.comp haffine hmap
      · have hfun : phiDown M q a = (phiUp N q a) ∘ (fun x : ℝ => a - x) := by
          funext x
          simp only [Function.comp_apply]
          exact (Noba2021.Bridges.dualExitTransform M N hX q a x).1.symm
        rw [hfun]
        exact hCN.1.comp haffine hmap
  intro a ha
  exact ⟨(hC1 a ha).1, (hC1 a ha).2,
    Noba2021.Bridges.exitRegularFromC1 M q hC1⟩
