-- Prove2me | solution 1 for noCreepingTripleEventEqualsSupportedQuintupleRectangleV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:16:32.819402+00:00
-- url     : https://prove2.me/submissions/ee7c9347-24d5-4043-af06-4f903424f304

import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X L : NNReal → Ω → ℝ) (x : ℝ) (hx : 0 < x)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hL : Kyprianou.Ch05.IsLeftLimitVersion P X L)
    (Au Av Ay : Set ℝ)
    (hOver : ∀ᵐ w ∂P, let death : Ω → WithTop NNReal := fun _ => ⊤
      Kyprianou.Ch05.PassageFinite X death x w →
        0 < X (Kyprianou.Ch05.passageFiniteTime X death x w) w - x) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      Kyprianou.Ch05.PassageFinite X death x w ∧
      X t w-x ∈ Au ∧ x-L t w ∈ Av ∧ x-maximumBeforeUpcrossing X x w ∈ Ay} =
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      let g := lastMaximumContactBeforeUpcrossing X x w
      let h := maximumBeforeUpcrossing X x w
      Kyprianou.Ch05.PassageFinite X death x w ∧
      t-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
      X t w-x ∈ Au ∩ Ioi 0 ∧ x-L t w ∈ Av ∩ Ici (0 : ℝ) ∧ x-h ∈ Ay ∩ Icc (0 : ℝ) x} := by
  let death : Ω → WithTop NNReal := fun _ => ⊤
  apply measure_congr
  filter_upwards [hL,hX.2.1,hX.2.2.2.2,hOver] with w hwL h0 hw hO
  let t := Kyprianou.Ch05.passageFiniteTime X death x w
  let h := sSup {z : ℝ | ∃ r : NNReal, r < t ∧ z = X r w}
  change (Kyprianou.Ch05.PassageFinite X death x w ∧
      X t w-x ∈ Au ∧ x-L t w ∈ Av ∧ x-h ∈ Ay) =
    (Kyprianou.Ch05.PassageFinite X death x w ∧
      t-lastMaximumContactBeforeUpcrossing X x w ∈ (univ : Set NNReal) ∧
      lastMaximumContactBeforeUpcrossing X x w ∈ (univ : Set NNReal) ∧
      X t w-x ∈ Au ∩ Ioi 0 ∧ x-L t w ∈ Av ∩ Ici (0 : ℝ) ∧ x-h ∈ Ay ∩ Icc (0 : ℝ) x)
  apply propext
  constructor
  · rintro ⟨hFin,hu,hv,hy⟩
    have hPositive : 0 < X t w - x := hO hFin
    have hXp : x < X t w := sub_pos.mp hPositive
    have hX0 : X 0 w ≤ x := by rw [h0]; exact hx.le
    obtain ⟨ht,_,hPre⟩ := (strictUpcrossingPositiveOvershootSelectsUniqueTimeV1 X w x hX0 t).1
      ⟨hFin,rfl,hXp⟩
    have hHb : BddAbove {z : ℝ | ∃ r : NNReal, r < t ∧ z = X r w} :=
      ⟨x,by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr⟩
    have hz : 0 ≤ h := by
      have h0le := le_csSup hHb (show X 0 w ∈ {z : ℝ | ∃ r : NNReal, r < t ∧ z = X r w}
        from ⟨0,ht,rfl⟩)
      simpa [h0] using h0le
    have hhx : h ≤ x := csSup_le ⟨X 0 w,0,ht,rfl⟩ (by rintro _ ⟨r,hr,rfl⟩; exact hPre r hr)
    have hTL : Tendsto Real.toNNReal (𝓝[<] (t : ℝ)) (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        by_cases hu0 : 0 ≤ u
        · exact (Real.toNNReal_lt_iff_lt_coe hu0).2 hu
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hu0)]
          exact ht
    letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    letI : (𝓝[<] t).NeBot := hTL.neBot
    have hLx : L t w ≤ x := le_of_tendsto (hwL t ht) (by
      filter_upwards [self_mem_nhdsWithin (s := Iio t)] with r hr
      exact hPre r hr)
    exact ⟨hFin,trivial,trivial,⟨hu,hPositive⟩,⟨hv,sub_nonneg.mpr hLx⟩,
      ⟨hy,sub_nonneg.mpr hhx,by linarith⟩⟩
  · rintro ⟨hFin,_,_,hOver',hV,hY⟩
    exact ⟨hFin,hOver'.1,hV.1,hY.1⟩
