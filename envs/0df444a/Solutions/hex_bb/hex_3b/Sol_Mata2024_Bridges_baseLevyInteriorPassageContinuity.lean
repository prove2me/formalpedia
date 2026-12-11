-- Prove2me | solution 1 for Mata2024.Bridges.baseLevyInteriorPassageContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:44:55.393078+00:00
-- url     : https://prove2.me/submissions/8ca56592-0b21-46bb-bbcf-aa7380d4c060

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_cf.hex_82.Thm_Mata2024_Bridges_baseLevyNotCompoundPoisson
import Theorems.hex_95.hex_6c.Thm_Mata2024_Bridges_levyRunningSupNoPositivePlateau
import Theorems.hex_e2.hex_37.Thm_Mata2024_Bridges_strictPassageContinuousOfNoSupPlateau
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b x : ℝ) (hx : x∈Ioo 0 b) :
    let U (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstAbove (fun t w => y+M.X t w) b ω
    let D (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstBelow (fun t w => y+M.X t w) 0 ω
    ∀ᵐ ω ∂P, ContinuousAt (fun y => U y ω) x ∧ ContinuousAt (fun y => D y ω) x := by
  dsimp only
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let T (c : ℝ) (ω : Ω) (a : ℝ) : ℝ≥0∞ :=
    Noba2021.firstAbove (fun t (_ : Unit) => c * M.X t ω) a ()
  have hn := Mata2024.Bridges.baseLevyNotCompoundPoisson M hM
  have noLevels (a : ℝ) := Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P M.X
    (Noba2021.Bridges.realLevyLawAdapter N) hn a
  have hT (c a : ℝ) (hc : c ≠ 0) (ha : 0 < a) :
      ∀ᵐ ω ∂P, ContinuousAt (T c ω) a := by
    have H := Mata2024.Bridges.levyRunningSupNoPositivePlateau N noLevels c a hc ha
    filter_upwards [M.levy.cadlag_ae,H] with ω hP h
    let X (t : ℝ≥0) : ℝ := c * M.X t ω
    have cad : IsCadlag X := by
      intro t
      obtain ⟨hRight,l,hLeft⟩ := hP t
      exact ⟨continuousWithinAt_const.mul hRight,c*l,tendsto_const_nhds.mul hLeft⟩
    have z : X 0 = 0 := by simp [X,congrFun M.levy.start_zero ω]
    exact Mata2024.Bridges.strictPassageContinuousOfNoSupPlateau X cad z a ha h
  filter_upwards [hT 1 (b-x) one_ne_zero (sub_pos.mpr hx.2),hT (-1) x (by norm_num) hx.1]
    with ω hu hl
  have upper (y : ℝ) : (firstAbove (fun t w => y+M.X t w) b ω:ℝ≥0∞) = T 1 ω (b-y) := by
    unfold firstAbove T Noba2021.firstAbove
    congr 1
    ext z
    simp only [mem_setOf_eq,one_mul]
    apply exists_congr
    intro t
    rw [sub_lt_iff_lt_add,add_comm]
  have lower (y : ℝ) : (firstBelow (fun t w => y+M.X t w) 0 ω:ℝ≥0∞) = T (-1) ω y := by
    unfold firstBelow T Noba2021.firstAbove
    congr 1
    ext z
    simp only [mem_setOf_eq,neg_one_mul]
    apply exists_congr
    intro t
    rw [lt_neg_iff_add_neg]
  simp_rw [upper,lower]
  exact ⟨hu.comp (continuousAt_const.sub continuousAt_id),hl⟩
