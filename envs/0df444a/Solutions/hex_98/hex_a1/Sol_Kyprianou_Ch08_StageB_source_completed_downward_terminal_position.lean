-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_completed_downward_terminal_position
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:42:17.963423+00:00
-- url     : https://prove2.me/submissions/ecad8adb-1a58-4d87-882d-fd1939824fab

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_0a.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result81_strict_exit_clocks_aemeasurable
import Theorems.hex_73.hex_64.Thm_rogozinRawPathStrictPassageTerminalBoundEventV1

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (a : ℝ) :
    let N := fun (t : ℝ≥0) (w : Ω) => -D.X t w
    let T := firstEntranceTime N 0 (Ioi a)
    (@Measurable (NullMeasurableSpace Ω P) _ _ _ T) ∧
    (@Measurable (NullMeasurableSpace Ω P) ℝ _ _
      (fun w => -D.X ((T w).untopD 0) w)) := by
  classical
  let Nc : Type := NullMeasurableSpace Ω P
  let Pc := P.completion
  let N := fun (t : ℝ≥0) (w : Nc) => -D.X t w
  let T : Nc → ℝ≥0∞ := firstEntranceTime N 0 (Ioi a)
  let Y := fun w : Nc => -D.X ((T w).untopD 0) w
  have hPass : T = tauMinus (shifted D.X a) 0 := by
    funext w
    unfold T firstEntranceTime tauMinus shifted N
    congr 1
    ext t
    simp only [mem_image, mem_setOf_eq, mem_Ioi, zero_add]
    apply exists_congr
    intro u
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,h3,by linarith⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨h1,by linarith⟩,h2⟩
  have hT : @Measurable (NullMeasurableSpace Ω P) _ _ _ T := by
    rw [hPass]
    exact (source_result81_strict_exit_clocks_aemeasurable Ω P D a 0).2.nullMeasurable
  refine ⟨hT, measurable_of_Iic ?_⟩
  intro b
  obtain ⟨S, hS, hSpec⟩ := rogozinRawPathStrictPassageTerminalBoundEventV1 a b
  have hzero (w : Ω) : D.X 0 w = 0 := congrFun D.levy.start_zero w
  have hCoord (t : ℝ≥0) : Measurable (N t) := by
    have ht := (D.levy.stationary_increments (0 : ℝ≥0) t).aemeasurable_fst
    have ht' : AEMeasurable (D.X t) P := by
      rw [zero_add] at ht
      change AEMeasurable (fun w => D.X t w - D.X 0 w) P at ht
      simpa only [hzero, sub_zero] using ht
    exact ht'.neg.nullMeasurable
  let Q := fun w : Nc => ((0 : ℝ), fun t : ℝ≥0 => N t w)
  have hQ : Measurable Q := measurable_const.prodMk (measurable_pi_lambda _ hCoord)
  have hMeas : MeasurableSet (Q ⁻¹' S ∪ {w : Nc | T w = ⊤ ∧ 0 ≤ b}) := by
    apply (hQ hS).union
    by_cases hb : 0 ≤ b
    · convert hT (measurableSet_singleton (⊤ : ℝ≥0∞)) using 1
      ext w
      simp [hb]
    · convert (MeasurableSet.empty : MeasurableSet (∅ : Set Nc)) using 1
      ext w
      simp [hb]
  apply (NullMeasurableSet.congr (μ := Pc) hMeas.nullMeasurableSet ?_).measurable_of_complete
  filter_upwards [D.levy.cadlag_ae] with w hw
  have hh := hSpec 0 (fun t : ℝ≥0 => N t w) (fun t => (hw t).1.neg)
  have hEq : firstEntranceTime (fun t (_ : Unit) => N t w) 0 (Ioi a) () = T w := rfl
  rw [hEq] at hh
  apply propext
  change (Q w ∈ S ∨ (T w = ⊤ ∧ 0 ≤ b)) ↔ Y w ≤ b
  change ((0,fun t => N t w) ∈ S ∨ (T w = ⊤ ∧ 0 ≤ b)) ↔ Y w ≤ b
  rw [hh]
  simp only [zero_add]
  change ((T w ≠ (⊤ : WithTop ℝ≥0) ∧ N ((T w).untopD 0) w ≤ b) ∨
    (T w = (⊤ : WithTop ℝ≥0) ∧ 0 ≤ b)) ↔ N ((T w).untopD 0) w ≤ b
  by_cases hWt : T w = (⊤ : WithTop ℝ≥0)
  · rw [hWt]
    have hz : N ((⊤ : WithTop ℝ≥0).untopD 0) w = 0 := by
      change -D.X 0 w = 0
      exact neg_eq_zero.mpr (hzero w)
    rw [hz]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact (h rfl).elim
      · exact h
    · exact fun hb => Or.inr ⟨rfl,hb⟩
  · constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact (hWt h).elim
    · exact fun hb => Or.inl ⟨hWt,hb⟩
