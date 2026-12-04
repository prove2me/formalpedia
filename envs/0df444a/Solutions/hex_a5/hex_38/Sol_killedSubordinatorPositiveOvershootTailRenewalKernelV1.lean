-- Prove2me | solution 1 for killedSubordinatorPositiveOvershootTailRenewalKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:35:22.377044+00:00
-- url     : https://prove2.me/submissions/f96e17ec-cbc7-41be-a184-26da0350acc7

import Theorems.hex_fc.hex_56.Thm_Kyprianou_Ch05_killedJointPassageKernel
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Ω → ℝ) (D : Ω → WithTop NNReal)
    (eta d : ℝ) (PiH : Measure ℝ) (phi : ℝ → ℝ)
    (hK : IsKilledSubordinator P Y D eta)
    (hT : IsKilledLaplaceTriplet eta d PiH phi)
    (hLap : ∀ (t : NNReal) (q : ℝ), 0 ≤ q →
      (∫ w, Real.exp (-q * Y t w) ∂P) = Real.exp (-(t : ℝ) * (phi q - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (U : ℝ → Measure ℝ) (hU : IsKilledPotentialFamily P Y D U)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    P {w | PassageFinite Y D x w ∧ y < passageOvershoot Y D x w} =
      ∫⁻ h in Icc 0 x, PiH (Ioi (y+x-h)) ∂(U 0) := by
  have he : P {w | PassageFinite Y D x w ∧ y < passageOvershoot Y D x w} =
      positiveJointPassageLaw P Y Yleft D x (Ioi y) (Icc 0 x) := by
    unfold positiveJointPassageLaw
    apply measure_congr
    filter_upwards [hK.1.2,hLeft] with w hMon hL
    change (PassageFinite Y D x w ∧ y < passageOvershoot Y D x w) =
      (PassageFinite Y D x w ∧ 0 < passageOvershoot Y D x w ∧
        passageOvershoot Y D x w ∈ Ioi y ∧ passageUndershoot Y Yleft D x w ∈ Icc 0 x)
    apply propext
    constructor
    · rintro ⟨hFin,hOver⟩
      let t : NNReal := passageFiniteTime Y D x w
      let C : Set NNReal := {u | 0 < u ∧ (u : WithTop NNReal) < D w ∧ x < Y u w}
      have hc : (t : WithTop NNReal) = strictUpcrossing Y D x w := by
        obtain ⟨q,hq⟩ := WithTop.ne_top_iff_exists.mp hFin
        change (↑((strictUpcrossing Y D x w).untopD 0) : WithTop NNReal) = _
        rw [← hq,WithTop.untopD_coe]
      have hX0 : Y 0 w = 0 := congrFun hK.1.1.start_zero w
      have ht : 0 < t := by
        by_contra h
        have hz : t = 0 := le_antisymm (le_of_not_gt h) zero_le
        change y < Y t w - x at hOver
        rw [hz,hX0] at hOver
        linarith
      have hC : C.Nonempty := by
        by_contra hn
        rw [Set.not_nonempty_iff_eq_empty] at hn
        apply hFin
        change sInf ((fun t : NNReal => (t : WithTop NNReal)) '' C) = ⊤
        rw [hn, Set.image_empty, sInf_empty]
      obtain ⟨u, hu⟩ := hC
      have htd : (t : WithTop NNReal) < D w := by
        rw [hc]
        exact (sInf_le (show (u : WithTop NNReal) ∈ (fun s : NNReal => (s : WithTop NNReal)) '' C
          from ⟨u,hu,rfl⟩)).trans_lt hu.2.1
      have hp (r : NNReal) (hr : r < t) : Y r w ≤ x := by
        by_cases hz : r = 0
        · rw [hz,hX0]; exact hx.le
        · by_contra! hxr
          have hrt : (r : WithTop NNReal) < (t : WithTop NNReal) := by exact_mod_cast hr
          have hmem : r ∈ C := ⟨pos_of_ne_zero hz,hrt.trans htd,hxr⟩
          have hh : strictUpcrossing Y D x w ≤ (r : WithTop NNReal) :=
            sInf_le (show (r : WithTop NNReal) ∈ (fun s : NNReal => (s : WithTop NNReal)) '' C
              from ⟨r,hmem,rfl⟩)
          rw [← hc] at hh
          exact (not_le_of_gt hrt) hh
      have hT : Tendsto Real.toNNReal (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          by_cases hr0 : 0 ≤ r
          · exact (Real.toNNReal_lt_iff_lt_coe hr0).2 hr
          · rw [Real.toNNReal_of_nonpos (le_of_not_ge hr0)]
            exact ht
      letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
      letI : (𝓝[<] t).NeBot := hT.neBot
      have hLx : Yleft t w ≤ x := le_of_tendsto (hL t ht) (by
        filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr
        exact hp r hr)
      have hL0 : 0 ≤ Yleft t w := ge_of_tendsto (hL t ht)
        (Filter.Eventually.of_forall fun r => by simpa [hX0] using hMon (show 0 ≤ r from zero_le))
      exact ⟨hFin,hy.trans hOver,hOver,⟨sub_nonneg.mpr hLx,by show x-Yleft t w ≤ x; linarith⟩⟩
    · rintro ⟨hFin,_,hy',_⟩
      exact ⟨hFin,hy'⟩
  rw [he, killedJointPassageKernel P Y Yleft D eta d PiH phi hK hT hLap hLeft U hU x hx
    (Ioi y) (Icc 0 x) measurableSet_Ioi measurableSet_Icc (fun _ h => hy.trans h) subset_rfl]
  unfold jumpPotentialKernel
  apply setLIntegral_congr_fun measurableSet_Icc
  intro h hh
  have hband : x-h ∈ Icc (0 : ℝ) x := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  let B : Set ℝ := Ioi (y+x-h)
  have he' : (fun z : ℝ => if z-(x-h) ∈ Ioi y ∧ x-h ∈ Icc 0 x then (1 : ENNReal) else 0) =
      B.indicator (fun _ => 1) := by
    funext z
    have hz : z-(x-h) ∈ Ioi y ↔ z ∈ B := by change y < z-(x-h) ↔ y+x-h < z; constructor <;> intro h <;> linarith
    by_cases hz' : z ∈ B <;> simp [hband,hz,hz']
  have hmeas : MeasurableSet B := measurableSet_Ioi
  calc
    _ = ∫⁻ z in Ioi (x-h), B.indicator (fun _ => (1 : ENNReal)) z ∂PiH := by
      dsimp only
      apply lintegral_congr
      intro z
      have hz : z-(x-h) ∈ Ioi y ↔ z ∈ B := by
        change y < z-(x-h) ↔ y+x-h < z
        constructor <;> intro h <;> linarith
      by_cases hz' : z ∈ B <;> simp [hband,hz,hz']
    _ = (PiH.restrict (Ioi (x-h))) B := lintegral_indicator_one hmeas
    _ = _ := by
      rw [Measure.restrict_apply hmeas]
      rw [inter_eq_left.mpr (show B ⊆ Ioi (x-h) from fun z hz => by
        change y+x-h < z at hz; exact Set.mem_Ioi.mpr (by linarith))]
