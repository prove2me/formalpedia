-- Prove2me | solution 1 for regularAdmissibleMaximumClockPositiveRescaleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:34:57.080257+00:00
-- url     : https://prove2.me/submissions/e51a3d92-d397-4a72-8287-885a7ea81502

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem positiveClockRescalePreservesSupportV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (c : NNReal) (hc : 0 < c) (h : HasLocalTimeSupportAtMaximum X L w) :
    HasLocalTimeSupportAtMaximum X (fun t z => c*L t z) w := by
  obtain ⟨f,hf,hs⟩ := h
  refine ⟨c • f,?_,?_⟩
  · intro t
    change (c:ℝ) * f t = ((c*L t w : NNReal):ℝ)
    rw [hf,NNReal.coe_mul]
  · let A := f.measure + ENNReal.ofReal (L 0 w:ℝ) • Measure.dirac (0:NNReal)
    have hA : (c • f).measure +
        ENNReal.ofReal ((↑(c*L 0 w)):ℝ) • Measure.dirac (0:NNReal) = (c:ENNReal) • A := by
      rw [StieltjesFunction.measure_smul]
      change (c:ENNReal) • f.measure +
        ENNReal.ofReal ((↑(c*L 0 w)):ℝ) • Measure.dirac (0:NNReal) = (c:ENNReal) • A
      unfold A
      rw [smul_add,NNReal.coe_mul,ENNReal.ofReal_mul c.coe_nonneg,ENNReal.ofReal_coe_nnreal,mul_smul]
    change ((c • f).measure + ENNReal.ofReal ((↑(c*L 0 w)):ℝ) • Measure.dirac (0:NNReal)).support = _
    rw [hA,← hs]
    change (((c:ENNReal) • A):Measure NNReal).support = A.support
    ext t
    simp only [Measure.mem_support_iff_forall,Measure.smul_apply,smul_eq_mul]
    constructor
    · intro h U hU
      exact pos_of_ne_zero (fun hn => by simpa [hn] using h U hU)
    · intro h U hU
      have hc' : (c:ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
      exact pos_of_ne_zero (mul_ne_zero hc' (h U hU).ne')

private theorem positiveClockRescalePreservesRegenerationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (c : NNReal) (h : LocalTimeRegeneration P F X L) :
    LocalTimeRegeneration P F X (fun t z => c*L t z) := by
  intro T hT hNull A hA B hB
  let Q (f : NNReal → ℝ × ℝ × NNReal) (t : NNReal) : ℝ × ℝ × NNReal :=
    ((f t).1,(f t).2.1,c*(f t).2.2)
  have hQ : Measurable Q := by
    apply measurable_pi_lambda
    intro t
    dsimp [Q]
    exact ((measurable_pi_apply t).fst).prodMk
      (((measurable_pi_apply t).snd.fst).prodMk ((measurable_pi_apply t).snd.snd.const_mul c))
  have h1 (w : Ω) : OriginalLocalTimeTriple X (fun t z => c*L t z) w = Q (OriginalLocalTimeTriple X L w) := by
    funext t
    simp [OriginalLocalTimeTriple,Q,mul_tsub]
  have h2 (w : Ω) :
      ShiftedLocalTimeTriple X (fun t z => c*L t z) T w = Q (ShiftedLocalTimeTriple X L T w) := by
    funext t
    by_cases hw : T w = ⊤
    · simp [ShiftedLocalTimeTriple,Q,hw]
    · simp [ShiftedLocalTimeTriple,Q,hw,mul_tsub]
  simpa only [h1,h2,mem_preimage] using h T hT hNull A hA (Q ⁻¹' B) (hB.preimage hQ)

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : NNReal → MeasurableSpace Ω) (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hReg : IsRegularFor P X 0 (Ici 0)) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (c : NNReal) (hc : 0 < c) :
    IsAdmissibleLocalTimeAtMaximum P F X (fun t w => c*L t w) ∧
      ∀ (t : NNReal) (w : Ω), inverseLocalTime (fun t z => c*L t z) t w = inverseLocalTime L (t/c) w := by
  obtain ⟨hF,hRC,hm,hPath,hPositive,hRegen,hCont,_⟩ := hL
  refine ⟨⟨hF,hRC,fun t => (hm t).const_mul c,?_,?_,
    positiveClockRescalePreservesRegenerationV1 P F X L c hRegen,?_,?_⟩,?_⟩
  · filter_upwards [hPath] with w hw
    refine ⟨fun t => continuousWithinAt_const.mul (hw.1 t),?_,
      positiveClockRescalePreservesSupportV1 X L w c hc hw.2.2⟩
    intro s t hst
    exact mul_le_mul_of_nonneg_left (hw.2.1 hst) hc.le
  · obtain ⟨t,ht⟩ := hPositive
    have he : {w : Ω | c*L t w ≠ 0} = {w : Ω | L t w ≠ 0} := by
      ext w
      change (c*L t w ≠ 0) ↔ L t w ≠ 0
      exact ⟨fun h he => h (by rw [he,mul_zero]),fun h => mul_ne_zero hc.ne' h⟩
    exact ⟨t,by rw [he]; exact ht⟩
  · intro h
    filter_upwards [hCont h] with w hw
    exact ⟨continuous_const.mul hw.1,by simp [hw.2]⟩
  · intro hI
    unfold IsRegularFor at hReg
    unfold IsIrregularFor at hI
    rw [hI] at hReg
    exact (zero_ne_one hReg).elim
  · intro t w
    unfold inverseLocalTime
    have he : {s : NNReal | t < c*L s w} = {s : NNReal | t/c < L s w} := by
      ext s
      simp only [mem_setOf_eq]
      rw [div_lt_iff₀ hc,mul_comm]
    rw [he]
