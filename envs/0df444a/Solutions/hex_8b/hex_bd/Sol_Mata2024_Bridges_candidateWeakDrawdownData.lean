-- Prove2me | solution 1 for Mata2024.Bridges.candidateWeakDrawdownData
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:14:14.252806+00:00
-- url     : https://prove2.me/submissions/c14b81a2-5f4e-4ec4-93b9-5a66528cc2ea

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e4.hex_d7.Thm_Mata2024_Bridges_canonicalDrawdownVersionForWeakPassage
import Theorems.hex_9d.hex_c2.Thm_Mata2024_Bridges_drawdownQuasiLeftContinuous
import Theorems.hex_3d.hex_09.Thm_Mata2024_Bridges_weakDrawdownAsIncreasingStrict
import Theorems.hex_97.hex_5e.Thm_Mata2024_Bridges_weakBelowShiftedDrawdown
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (a : ℝ) (ha : 0 < a) (b : ℕ → ℝ) (hB : Monotone b)
    (hba : ∀ n, b n < a) (hb : Tendsto b atTop (𝓝 a)) :
    ∃ (D : ℝ≥0→Ω→ℝ) (T : Ω → WithTop ℝ≥0),
      Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ y, Measurable (fun ω => (Noba2021.firstAbove D y ω : ℝ≥0∞))) ∧
      Measurable (fun ω => (T ω : ℝ≥0∞)) ∧
      (∀ ω, Tendsto (fun n => Noba2021.firstAbove D (b n) ω) atTop (𝓝 (T ω))) ∧
      (∀ ω n, Noba2021.firstAbove D (b n) ω ≤ T ω) ∧
      (∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < T ω → D s ω < a) ∧
      (∀ᵐ ω ∂P, (∀ t, upper M a a t ω = a-D t ω) ∧ weakBelow (upper M a a) 0 ω = T ω) ∧
      (∀ᵐ ω ∂P, ∀ y ≥ 0, (∀ t,upper M y y t ω = y-D t ω) ∧
        strictBelow (upper M y y) 0 ω = Noba2021.firstAbove D y ω) := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨D,hA,hR,hmD,hmT,_,hEq,hZ,hStrong⟩ :=
    Mata2024.Bridges.canonicalDrawdownVersionForWeakPassage M
  have hQL := Mata2024.Bridges.drawdownQuasiLeftContinuous N D hEq
  obtain ⟨T,hT,hlim,hWeak⟩ := Mata2024.Bridges.weakDrawdownAsIncreasingStrict N D hA
    (Eventually.of_forall hR) hZ hQL a ha b hB hba hb
  have ht : Measurable (fun ω => (T ω : ℝ≥0∞)) :=
    hT.measurable.mono hT.measurableSpace_le le_rfl
  have hle (ω : Ω) (n : ℕ) : Noba2021.firstAbove D (b n) ω ≤ T ω := by
    apply ge_of_tendsto (hlim ω)
    filter_upwards [eventually_ge_atTop n] with i hi
    exact (Noba2021.Bridges.strictPassageOrder D D ω _ _ (hB hi) (fun _ => le_rfl)).1
  have hY : ∀ᵐ ω ∂P, ∀ t, upper M a a t ω = a-D t ω :=
    hStrong.mono (fun _ h => (h a ha.le).1)
  exact ⟨D,T,hmD,hmT,ht,hlim,hle,hWeak.mono (fun _ h => h.2),
    Mata2024.Bridges.weakBelowShiftedDrawdown P (upper M a a) D T a hY
      (hWeak.mono (fun _ h => h.1)),hStrong⟩
