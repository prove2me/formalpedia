-- Prove2me | solution 1 for stoppedPathAndTimeHistoryObservableV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T09:44:27.209506+00:00
-- url     : https://prove2.me/submissions/97be1f83-028b-4edf-b18a-4c941b090c3b

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Kyprianou.Ch06 Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (T : Ω → WithTop NNReal)
    (hF : Kyprianou.Ch06.IsFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Ω), P A = 0 → @MeasurableSet Ω (F t) A)
    (hAdapted : ∀ t : NNReal, @Measurable Ω ℝ (F t) inferInstance (X t))
    (hStop : IsStopTime F T)
    (hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
    @Measurable Ω (NNReal × (NNReal → ℝ)) (InformationAtStop F T) inferInstance
      (fun w => ((T w).untopD 0,fun u => X (min u ((T w).untopD 0)) w)) := by
  obtain ⟨E,hE,hEeq⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  intro A hA
  apply MeasurableSpace.measurableSet_generateFrom
  change ∀ t : NNReal, @MeasurableSet Ω (F t)
    ({w | ((T w).untopD 0,fun u => X (min u ((T w).untopD 0)) w) ∈ A} ∩ {w | T w ≤ (t : WithTop NNReal)})
  intro t
  letI : MeasurableSpace Ω := F t
  let stop (w : Ω) := (min (T w) (t : WithTop NNReal)).untopD 0
  have he (w : Ω) : ((stop w : NNReal) : WithTop NNReal) = min (T w) (t : WithTop NNReal) := by
    let x := min (T w) (t : WithTop NNReal)
    have hx : x ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    obtain ⟨k,hk⟩ := WithTop.ne_top_iff_exists.mp hx
    change ((x.untopD 0 : NNReal) : WithTop NNReal) = x
    rw [← hk,WithTop.untopD_coe]
  have hm : Measurable stop := by
    apply measurable_of_Iic
    intro u
    by_cases hu : t ≤ u
    · have hUn : stop ⁻¹' Iic u = Set.univ := by
        ext w
        simp only [Set.mem_preimage,Set.mem_Iic,Set.mem_univ,iff_true]
        exact WithTop.coe_le_coe.mp ((he w).trans_le ((min_le_right _ _).trans (WithTop.coe_le_coe.mpr hu)))
      rw [hUn]
      exact MeasurableSet.univ
    · have hEq : stop ⁻¹' Iic u = {w | T w ≤ (u : WithTop NNReal)} := by
        ext w
        change stop w ≤ u ↔ T w ≤ (u : WithTop NNReal)
        rw [← WithTop.coe_le_coe,he,min_le_iff]
        exact or_iff_left (fun h => hu (WithTop.coe_le_coe.mp h))
      rw [hEq]
      exact hF.1 (le_of_not_ge hu) _ (hStop u)
  let Z (w : Ω) (u : NNReal) := X (min u t) w
  have hz : Measurable Z := measurable_pi_lambda _ (fun u =>
    (hAdapted (min u t)).mono (hF.1 (min_le_right _ _)) le_rfl)
  let new (w : Ω) := (stop w, fun u => E (Z w,min u (stop w)))
  have hNew : Measurable new := by
    apply hm.prodMk
    apply measurable_pi_lambda
    intro u
    exact hE.comp (hz.prodMk (measurable_const.min hm))
  let live := {w | T w ≤ (t : WithTop NNReal)}
  let old (w : Ω) := ((T w).untopD 0,fun u => X (min u ((T w).untopD 0)) w)
  let good := {w | ∀ q, ContinuousWithinAt (fun u => X u w) (Ici q) q}
  have hNull : P goodᶜ = 0 := ae_iff.mp hRight
  have hGood : MeasurableSet good := (hComplete t goodᶜ hNull).of_compl
  have hEq (w : Ω) (hw : w ∈ good) (hl : w ∈ live) : old w = new w := by
    have hs : stop w = (T w).untopD 0 := by
      change T w ≤ (t : WithTop NNReal) at hl
      rw [show stop w = (min (T w) (t : WithTop NNReal)).untopD 0 from rfl,min_eq_left hl]
    apply Prod.ext hs.symm
    funext u
    have hStopLe : stop w ≤ t := WithTop.coe_le_coe.mp ((he w).trans_le (min_le_right _ _))
    have hZc (q : NNReal) : ContinuousWithinAt (Z w) (Ici q) q := by
      change ContinuousWithinAt (fun v => X (min v t) w) (Ici q) q
      have hcont : ContinuousWithinAt (fun v : NNReal => min v t) (Ici q) q :=
        (continuous_id.min continuous_const).continuousWithinAt
      have ht : Tendsto (fun v : NNReal => min v t) (nhdsWithin q (Ici q))
          (nhdsWithin (min q t) (Ici (min q t))) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hcont.tendsto,?_⟩
        filter_upwards [self_mem_nhdsWithin (s := Ici q)] with v hv
        change q ≤ v at hv
        exact min_le_min hv le_rfl
      exact (hw _).tendsto.comp ht
    change X (min u ((T w).untopD 0)) w = E (Z w,min u (stop w))
    rw [hEeq _ hZc]
    rw [show Z w (min u (stop w)) = X (min u (stop w)) w by
      simp only [Z,min_eq_left ((min_le_right u (stop w)).trans hStopLe)],hs]
  have hBad : MeasurableSet ((old ⁻¹' A ∩ live) \ good) :=
    hComplete t _ (measure_mono_null (fun _ h => h.2) hNull)
  have hCombined : old ⁻¹' A ∩ live = ((new ⁻¹' A ∩ live) ∩ good) ∪ ((old ⁻¹' A ∩ live) \ good) := by
    ext w
    constructor
    · rintro ⟨hw,hl⟩
      by_cases hg : w ∈ good
      · refine Or.inl ⟨⟨?_,hl⟩,hg⟩
        change old w ∈ A at hw
        change new w ∈ A
        rwa [← hEq w hg hl]
      · exact Or.inr ⟨⟨hw,hl⟩,hg⟩
    · rintro (⟨⟨hw,hl⟩,hg⟩ | ⟨hw,_⟩)
      · refine ⟨?_,hl⟩
        change old w ∈ A
        rwa [hEq w hg hl]
      · exact hw
  change MeasurableSet (old ⁻¹' A ∩ live)
  rw [hCombined]
  exact (((hNew hA).inter (hStop t)).inter hGood).union hBad
