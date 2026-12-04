-- Prove2me | solution 1 for actualAliveLadderPrefixHasExactRealLeftCoordinatesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:14:21.267668+00:00
-- url     : https://prove2.me/submissions/2f2c7a2d-5207-4730-9502-04f64b363d49

import Theorems.hex_36.hex_3e.Thm_Kyprianou_Ch06_WorkerC_boundedLadderPathCadlag
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_27.hex_66.Thm_actualInverseClockRealLeftLimitEqualsExistingClockLeftV1
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

private theorem positiveNNRealLeftNeighborhoodAux (s : NNReal) (hs : 0 < s) :
    (𝓝[<] s).NeBot := by
  have hCast : Tendsto Real.toNNReal (𝓝[<] (s:ℝ)) (𝓝[<] s) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (s:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Iio (s:ℝ))] with a ha
      change a < (s:ℝ) at ha
      by_cases hz : 0 ≤ a
      · exact (Real.toNNReal_lt_iff_lt_coe hz).2 ha
      · rw [Real.toNNReal_of_nonpos (le_of_not_ge hz)]
        exact hs
  letI : (𝓝[<] (s:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact hCast.neBot

/-- Every deterministic living cutoff of the actual ladder gives
bounded càdlàg raw-path coordinates and the exact left time/height
used by the chronological certificate. -/
theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hPath : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t ∧
      (t=0 ∨ ∃ a : ℝ,Tendsto (fun u => X u w) (𝓝[<] t) (𝓝 a)))
    (h0 : inverseLocalTime L 0 w = (0:WithTop NNReal))
    (hX0 : X 0 w = 0) (hM : ∀ t, 0 ≤ runningMaximum X t w)
    (b : NNReal)
    (hB : (b:WithTop NNReal) < sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)) :
    let f (t : NNReal) : ℝ := ((inverseLocalTime L (min t b) w).untopD 0:NNReal)
    let g (t : NNReal) : ℝ :=
      ((runningMaximum X ((inverseLocalTime L (min t b) w).untopD 0) w).toNNReal:ℝ)
    Monotone f ∧ Monotone g ∧ g 0 = 0 ∧
    (∀ t, ContinuousWithinAt f (Ici t) t) ∧
    (∀ t, ContinuousWithinAt g (Ici t) t) ∧
    (∀ s : NNReal, 0 < s → s ≤ b →
      Function.leftLim f s = ((inverseLocalTimeLeft L s w).untopD 0:NNReal) ∧
      Function.leftLim g s =
        sSup {z : ℝ | ∃ r < s, z = runningMaximum X ((inverseLocalTime L r w).untopD 0) w}) := by
  dsimp only
  let τ (t : NNReal) := inverseLocalTime L t w
  let f (t : NNReal) : ℝ := ((τ (min t b)).untopD (0:NNReal) : NNReal)
  let g (t : NNReal) : ℝ := (runningMaximum X ((τ (min t b)).untopD 0) w).toNNReal
  have hFin : τ b ≠ ⊤ :=
    ((Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 b).mp hB
  obtain ⟨hmF,hmG,hCont⟩ :=
    Kyprianou.Ch06.WorkerC.boundedLadderPathCadlag X L w b hFin hPath
  have hf : Monotone f := fun _ _ ht => NNReal.coe_le_coe.mpr (hmF ht)
  have hg : Monotone g := fun _ _ ht => NNReal.coe_le_coe.mpr (hmG ht)
  have hG0 : g 0 = 0 := by simp [g,τ,h0,runningMaximum,hX0]
  refine ⟨hf,hg,hG0,?_,?_,?_⟩
  · intro t
    exact NNReal.continuous_coe.continuousAt.comp_continuousWithinAt
      (continuous_fst.continuousAt.comp_continuousWithinAt (hCont t).1)
  · intro t
    exact NNReal.continuous_coe.continuousAt.comp_continuousWithinAt
      (continuous_snd.continuousAt.comp_continuousWithinAt (hCont t).1)
  · intro s hs hsb
    letI : (𝓝[<] s).NeBot := positiveNNRealLeftNeighborhoodAux s hs
    have hfinS : τ s ≠ ⊤ := by
      have h := (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 hsb
      exact ne_top_of_lt (h.trans_lt (lt_top_iff_ne_top.mpr hFin))
    have hLeft := (actualInverseClockRealLeftLimitEqualsExistingClockLeftV1 L w s hs hfinS).2.2
    have hLf : Function.leftLim f s = ((inverseLocalTimeLeft L s w).untopD 0:NNReal) := by
      apply leftLim_eq_of_tendsto
      apply hLeft.congr'
      filter_upwards [self_mem_nhdsWithin (s := Iio s)] with u hu
      simp [f,τ,min_eq_left (hu.le.trans hsb)]
    have hHg : (g '' Iio s) =
        {z : ℝ | ∃ r < s, z = runningMaximum X ((inverseLocalTime L r w).untopD 0) w} := by
      ext z
      constructor
      · rintro ⟨r,hr,rfl⟩
        exact ⟨r,hr,by simp [g,τ,min_eq_left (hr.le.trans hsb),Real.coe_toNNReal _ (hM _)]⟩
      · rintro ⟨r,hr,rfl⟩
        exact ⟨r,hr,by simp [g,τ,min_eq_left (hr.le.trans hsb),Real.coe_toNNReal _ (hM _)]⟩
    refine ⟨hLf,leftLim_eq_of_tendsto ?_⟩
    simpa only [← hHg] using (hg.tendsto_nhdsLT s)
