-- Prove2me | solution 1 for GlobalTheory.IwConst.Shear.volume_sheared_balls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:44:19.303869+00:00
-- url     : https://prove2.me/submissions/62cbef91-f29e-4814-a14f-8ff626986b13

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeShearedBalls
import Theorems.hex_52.hex_4b.Thm_GlobalTheory_IwConst_Shear_vol_ball_type
import Theorems.hex_05.hex_12.Thm_GlobalTheory_IwConst_Shear_vol_ell_three
import Theorems.hex_08.hex_85.Thm_GlobalTheory_IwConst_Shear_vol_shear
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Shear
namespace GlobalTheory.IwConst.Shear
theorem _root_.solution (a b c : ℕ) (ι : (Fin c → ℝ) →ₗ[ℝ] (Fin b → ℝ)) :
    volume {v : (Fin a → ℝ) × (Fin b → ℝ) × ((Fin a → ℝ) × (Fin c → ℝ)) |
      ∑ i, (v.1 i + v.2.2.1 i / Real.sqrt 2) ^ 2 + ∑ i, (v.2.1 i + ι v.2.2.2 i) ^ 2 +
        ∑ i, v.2.2.1 i ^ 2 / 2 ≤ 1 ∧ ∑ i, v.2.2.2 i ^ 2 ≤ 1} =
      ENNReal.ofReal ((2 : ℝ) ^ ((a : ℝ) / 2)) * ballVol (2 * a + b) * ballVol c := by
  have hι : Continuous ι := ι.continuous_of_finiteDimensional
  have hS : MeasurableSet {v : (Fin a → ℝ) × (Fin b → ℝ) × ((Fin a → ℝ) × (Fin c → ℝ)) |
      ∑ i, (v.1 i + v.2.2.1 i / Real.sqrt 2) ^ 2 + ∑ i, (v.2.1 i + ι v.2.2.2 i) ^ 2 +
        ∑ i, v.2.2.1 i ^ 2 / 2 ≤ 1 ∧ ∑ i, v.2.2.2 i ^ 2 ≤ 1} := by
    rw [Set.setOf_and]
    exact ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)).measurableSet
  have hs : MeasurableSet {v : ((Fin a → ℝ) × (Fin b → ℝ)) × ((Fin a → ℝ) × (Fin c → ℝ)) |
      ∑ i, v.1.1 i ^ 2 + ∑ i, v.1.2 i ^ 2 + ∑ i, v.2.1 i ^ 2 / 2 ≤ 1 ∧ ∑ i, v.2.2 i ^ 2 ≤ 1} := by
    rw [Set.setOf_and]
    exact ((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) continuous_const)).measurableSet
  have h1 := (volume_preserving_prodAssoc (α₁ := Fin a → ℝ) (β₁ := Fin b → ℝ)
    (γ₁ := (Fin a → ℝ) × (Fin c → ℝ))).measure_preimage hS.nullMeasurableSet
  have h2 := vol_shear ((volume : Measure (Fin a → ℝ)).prod (volume : Measure (Fin b → ℝ)))
    (volume : Measure ((Fin a → ℝ) × (Fin c → ℝ)))
    (fun z => ((fun i => z.1 i / Real.sqrt 2), ι z.2)) (Continuous.measurable (by fun_prop)) _ hs
  have h3 := (volume_preserving_prodAssoc (α₁ := (Fin a → ℝ) × (Fin b → ℝ)) (β₁ := Fin a → ℝ)
    (γ₁ := Fin c → ℝ)).measure_preimage hs.nullMeasurableSet
  rw [← h1]
  refine (h2.trans h3.symm).trans ?_
  rw [← vol_ell_three, ← vol_ball_type (Fin c) c (Fintype.card_fin c), ← Measure.prod_prod]
  rfl
end GlobalTheory.IwConst.Shear
