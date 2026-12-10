-- Prove2me | solution 1 for Mata2024.lemma4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:03:47.673985+00:00
-- url     : https://prove2.me/submissions/3b1820c1-ff93-4349-b0e9-4e210512ba7e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a9.hex_42.Thm_Mata2024_lemma4_1
import Theorems.hex_33.hex_45.Thm_Mata2024_map_value_bounds
import Theorems.hex_20.hex_39.Thm_Mata2024_Bridges_switchBarrierExteriorAffine
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (b : E → ℝ) (hb : Barriers S b) :
  supDist (V S β) (Vb S β b) < ⊤ := by
  classical
  obtain ⟨lo,hi,_,_,_,hBounds,C,hC⟩ := Mata2024.lemma4_1 S hS β hβ
  have hVb := (Mata2024.map_value_bounds S hS β hβ).2.2.2 b hb
  have hB (i : E) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≥ 0, |Vb S β b x i-x| ≤ K := by
    obtain ⟨K,hK⟩ := (hVb i).2
    let B := max (b i) 0
    have hE (x : ℝ) (hx : 0 ≤ x) (hxb : x ≤ B) :
        |Vb S β b x i-x| ≤ max K 0*(1+B)+B := by
      calc
        _ ≤ |Vb S β b x i|+|x| := abs_sub _ _
        _ ≤ K*(1+x)+x := by rw [abs_of_nonneg hx]; exact add_le_add_left (hK x hx) _
        _ ≤ _ := by
          gcongr
          exact le_max_left _ _
    let D := max K 0*(1+B)+B
    have hD : 0 ≤ D := by dsimp [D,B]; positivity
    refine ⟨D,hD,?_⟩
    intro x hx
    by_cases hxb : x ≤ B
    · exact hE x hx hxb
    · have H := Mata2024.Bridges.switchBarrierExteriorAffine S hS β hβ b hb i B (le_max_left _ _) x (le_of_not_ge hxb)
      rw [H]
      have E : Vb S β b B i + (x-B) - x = Vb S β b B i-B := by ring
      rw [E]
      exact hE B (le_max_right _ _) le_rfl
  let K (i : E) := Classical.choose (hB i)
  have hK0 (i : E) : 0 ≤ K i := (Classical.choose_spec (hB i)).1
  have hK (i : E) (x : ℝ) (hx : 0 ≤ x) : |Vb S β b x i-x| ≤ K i :=
    (Classical.choose_spec (hB i)).2 x hx
  let a (i : E) := |V S β 0 i|+|C i|+K i
  let d := ∑ i : E,a i
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := d))
  unfold supDist
  apply iSup_le
  intro x
  apply iSup_le
  intro i
  by_cases hx : 0 ≤ x
  · simp only [if_pos hx]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hLo,hVL,hVH⟩ := hBounds x hx i
    rw [hLo] at hVL
    rw [hC x hx i] at hVH
    have H := abs_le.mp (hK i x hx)
    have hA : |V S β x i-Vb S β b x i| ≤ a i := by
      apply abs_le.mpr
      dsimp [a]
      constructor <;> linarith [le_abs_self (V S β 0 i),neg_abs_le (V S β 0 i),
        le_abs_self (C i),neg_abs_le (C i),abs_nonneg (V S β 0 i),abs_nonneg (C i),H.1,H.2]
    exact hA.trans (Finset.single_le_sum (f := a)
      (fun j hj => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hK0 j)) (Finset.mem_univ i))
  · simp [hx]
