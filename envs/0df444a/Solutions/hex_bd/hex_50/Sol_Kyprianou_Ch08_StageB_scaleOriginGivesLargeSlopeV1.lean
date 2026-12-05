-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.scaleOriginGivesLargeSlopeV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:44:51.721258+00:00
-- url     : https://prove2.me/submissions/ffd79814-aaa1-453a-9d3a-d9556ade68f7

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_eb.hex_4c.Thm_Kyprianou_Ch08_StageB_laplaceScaleAbelianOriginV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (ψ W : ℝ → ℝ) (hW : IsQScale ψ 0 W)
    (hDomain : IsScaleTransformDomainBridge ψ 0)
    (b : ℝ) (hb : 0 < b) (hWb : W 0 < b⁻¹) :
    ∀ᶠ θ : ℝ in atTop, b < ψ θ/θ := by
  let a := max (Phi ψ 0) 0 + 1
  have ha : 0 < a := by
    dsimp [a]
    linarith [le_max_right (Phi ψ 0) 0]
  have hφa : Phi ψ 0 < a := by
    dsimp [a]
    linarith [le_max_left (Phi ψ 0) 0]
  let F : ℝ → ℝ := fun x => W (max x 0)
  have hF : Continuous F := continuousOn_univ.mp
    (hW.2.2.2.1.comp ((continuous_id.max continuous_const).continuousOn)
      (fun x _ => show 0 ≤ max x 0 from le_max_right _ _))
  have hWm : Measurable W := by
    have he : (Ici (0 : ℝ)).indicator F = W := by
      funext x
      by_cases hx : x ∈ Ici (0 : ℝ)
      · rw [indicator_of_mem hx]
        exact congrArg W (max_eq_left hx)
      · rw [indicator_of_notMem hx, hW.2.1 x (lt_of_not_ge hx)]
    rw [← he]
    exact hF.measurable.indicator measurableSet_Ici
  have H := laplaceScaleAbelianOriginV1 W hWm (hW.2.2.2.1 0 (Set.mem_Ici.mpr (le_refl (0 : ℝ))))
    (fun x _ => hW.2.2.1 x) hW.2.2.2.2.1 a ha (hW.2.2.2.2.2 a ha.le hφa).1
  filter_upwards [H.eventually (Iio_mem_nhds hWb),eventually_ge_atTop a] with θ hθ hθa
  have hθp := ha.trans_le hθa
  have hφθ := hφa.trans_le hθa
  have hψ := (hDomain.2 θ hθp.le).mp hφθ
  change θ * (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*W x) < b⁻¹ at hθ
  rw [(hW.2.2.2.2.2 θ hθp.le hφθ).2,sub_zero,← div_eq_mul_inv] at hθ
  have hh := (div_lt_iff₀ hψ).mp hθ
  apply (lt_div_iff₀ hθp).mpr
  calc
    b*θ < b*(b⁻¹*ψ θ) := mul_lt_mul_of_pos_left hh hb
    _ = ψ θ := by rw [← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul]
