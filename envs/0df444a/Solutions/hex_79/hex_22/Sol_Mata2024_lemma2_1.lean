-- Prove2me | solution 1 for Mata2024.lemma2_1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:11:54.708463+00:00
-- url     : https://prove2.me/submissions/ebff1050-14a1-4741-9df9-c380a3ac1e0a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Theorems.hex_bd.hex_02.Thm_Mata2024_Bridges_zeroBarrierCashFromUnitMoment
import Theorems.hex_a8.hex_26.Thm_Mata2024_Bridges_signedBarrierOccupation
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (b x : ℝ) (hb : Eligible M b) :
  let π := barrier M b x;
    Admissible M (q+r) x π ∧ dividendNPV P (q+r) π < ⊤ ∧
    injectionNPV P (q+r) π < ⊤ ∧
    terminalValue M q r β x w π = (barrierValue M q r β b x w : EReal) := by
  dsimp only
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have ha : 0 < q+r := add_pos hq hr
  have hor : Noba2021.Admissible N (q+r) x (Noba2021.barrier N b x) ∧
      Noba2021.dividendNPV P (q+r) (Noba2021.barrier N b x) < ⊤ ∧
      Noba2021.injectionNPV P (q+r) (Noba2021.barrier N b x) < ⊤ := by
    rcases hb with hp | ⟨rfl,hBV⟩
    · exact Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F N hM.1 (q+r) ha b x hp
    · exact Mata2024.Bridges.zeroBarrierCashFromUnitMoment P F N hM.1 (q+r) ha x hBV
  obtain ⟨hAdm,hL,hR⟩ : Admissible M (q+r) x (barrier M b x) ∧
      dividendNPV P (q+r) (barrier M b x) < ⊤ ∧
      injectionNPV P (q+r) (barrier M b x) < ⊤ := hor
  refine ⟨hAdm,hL,hR,?_⟩
  have hOcc := Mata2024.Bridges.signedBarrierOccupation P F M (q+r) b x ha hb w hw.1
  unfold terminalValue barrierValue v VL VR
  rw [hOcc,EReal.coe_add,EReal.coe_sub,EReal.coe_mul,EReal.coe_mul,
    EReal.coe_ennreal_toReal hL.ne,EReal.coe_ennreal_toReal hR.ne]
  rfl
