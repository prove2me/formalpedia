-- Prove2me | solution 1 for Mata2024.Bridges.ubvTopWeakStrict
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:54:13.881618+00:00
-- url     : https://prove2.me/submissions/a0f032c8-e00b-4518-ad77-dfd3e7f9bf7e

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_de.hex_e6.Thm_Mata2024_Bridges_positiveLeftApproximationSequence
import Theorems.hex_e4.hex_d7.Thm_Mata2024_Bridges_canonicalDrawdownVersionForWeakPassage
import Theorems.hex_9d.hex_c2.Thm_Mata2024_Bridges_drawdownQuasiLeftContinuous
import Theorems.hex_3d.hex_09.Thm_Mata2024_Bridges_weakDrawdownAsIncreasingStrict
import Theorems.hex_97.hex_5e.Thm_Mata2024_Bridges_weakBelowShiftedDrawdown
import Theorems.hex_03.hex_04.Thm_Noba2021_Bridges_drawdownPassageContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : ¬ BV M) (b : ℝ) (hb : 0 < b) :
    ∀ᵐ ω ∂P, weakBelow (upper M b b) 0 ω = strictBelow (upper M b b) 0 ω := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨D,hA,hR,hmD,hmT,_,hEq,hZ,hStrong⟩ :=
    Mata2024.Bridges.canonicalDrawdownVersionForWeakPassage M
  obtain ⟨bs,_,hbL,hbM,hbT⟩ := Mata2024.Bridges.positiveLeftApproximationSequence b hb
  have hQL := Mata2024.Bridges.drawdownQuasiLeftContinuous N D hEq
  obtain ⟨T,hT,hlim,hWeak⟩ := Mata2024.Bridges.weakDrawdownAsIncreasingStrict N D hA
    (Eventually.of_forall hR) hZ hQL b hb bs hbM hbL hbT
  have hW := Mata2024.Bridges.weakBelowShiftedDrawdown P (upper M b b) D T b
    (hStrong.mono (fun _ h => (h b hb.le).1)) (hWeak.mono (fun _ h => h.1))
  have hC := Noba2021.Bridges.drawdownPassageContinuous N
    (show ¬ Noba2021.BV N from hBV) D hA (Eventually.of_forall hR) hEq b
  filter_upwards [hW,hC,hStrong] with ω ho hc hs
  rw [ho.2,(hs b hb.le).2]
  exact tendsto_nhds_unique (hlim ω) (hc.tendsto.comp hbT)
