-- Prove2me | solution 1 for genuineBivariateLadderCutoffsPreserveModelRealLeftCoordinatesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:01:54.200036+00:00
-- url     : https://prove2.me/submissions/2565c9f6-c497-455d-8fa8-450dbb8762c6

import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
open Set Filter MeasureTheory Kyprianou.Ch06

private theorem constantExtensionOfPrefixPreservesBivariateCrossingInputsV1
    (f l : NNReal → ℝ) (b : NNReal)
    (hm : MonotoneOn f (Iic b))
    (hr : ∀ t ≤ b, ContinuousWithinAt f (Ici t) t)
    (hl : ∀ t, 0 < t → t ≤ b → Tendsto f (𝓝[<] t) (𝓝 (l t))) :
    let g (t : NNReal) := f (min t b)
    Monotone g ∧ g 0 = f 0 ∧
      (∀ t, ContinuousWithinAt g (Ici t) t) ∧
      (∀ t, 0 < t → t ≤ b → Function.leftLim g t = l t) := by
  dsimp only
  let g (t : NNReal) := f (min t b)
  have hzero : g 0 = f 0 := by simp [g, min_eq_left (show (0:NNReal) ≤ b from zero_le)]
  refine ⟨?_,hzero,?_,?_⟩
  · intro a c hac
    apply hm (show min a b ≤ b from min_le_right _ _)
      (show min c b ≤ b from min_le_right _ _)
    exact min_le_min hac le_rfl
  · intro t
    by_cases htb : t ≤ b
    · have hc : Tendsto (fun u : NNReal => min u b) (𝓝[≥] t) (𝓝[≥] t) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · have ht : Continuous (fun u : NNReal => min u b) :=
            continuous_id.min continuous_const
          have hh : Tendsto (fun u : NNReal => min u b) (𝓝[≥] t) (𝓝 (min t b)) :=
            (ht.tendsto t).mono_left nhdsWithin_le_nhds
          simpa only [min_eq_left htb] using hh
        · filter_upwards [self_mem_nhdsWithin (s := Ici t)] with u hu
          exact le_min hu htb
      change Tendsto g (𝓝[≥] t) (𝓝 (g t))
      have he : g t = f t := by simp [g,min_eq_left htb]
      rw [he]
      exact (hr t htb).tendsto.comp hc
    · have hbt : b ≤ t := le_of_lt (lt_of_not_ge htb)
      change Tendsto g (𝓝[≥] t) (𝓝 (g t))
      have he : g t = f b := by simp [g,min_eq_right hbt]
      rw [he]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ici t)] with u hu
      exact (congrArg f (min_eq_right (hbt.trans hu))).symm
  · intro t ht htb
    have hf : Tendsto Real.toNNReal (𝓝[<] (t:ℝ)) (𝓝[<] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,?_⟩
      · simpa using (continuous_real_toNNReal.tendsto (t:ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin (s := Iio (t:ℝ))] with a ha
        change a < (t:ℝ) at ha
        by_cases hz : 0 ≤ a
        · exact (Real.toNNReal_lt_iff_lt_coe hz).2 ha
        · rw [Real.toNNReal_of_nonpos (le_of_not_ge hz)]
          exact ht
    letI : (𝓝[<] (t:ℝ)).NeBot := nhdsWithin_Iio_neBot le_rfl
    letI : (𝓝[<] t).NeBot := hf.neBot
    change Function.leftLim g t = l t
    apply leftLim_eq_of_tendsto
    apply (hl t ht htb).congr'
    filter_upwards [self_mem_nhdsWithin (s := Iio t)] with u hu
    exact (congrArg f (min_eq_left (hu.le.trans htb))).symm

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Z : NNReal → Ω → NNReal × NNReal) (hZ : IsBivariateSubordinator P Z)
    (hZero : ∀ w, Z 0 w = (0,0)) :
    let f (w : Ω) (s : NNReal) : ℝ := (Z s w).1
    let g (w : Ω) (s : NNReal) : ℝ := (Z s w).2
    ∀ᵐ w ∂P, ∀ b : NNReal,
      Monotone (fun s => f w (min s b)) ∧ Monotone (fun s => g w (min s b)) ∧
      g w (min 0 b) = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => f w (min s b)) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (fun s => g w (min s b)) (Ici t) t) ∧
      (∀ s : NNReal, 0 < s → s ≤ b →
        Function.leftLim (fun t => f w (min t b)) s = Function.leftLim (f w) s ∧
        Function.leftLim (fun t => g w (min t b)) s = Function.leftLim (g w) s) := by
  dsimp only
  obtain ⟨_,_,hMono,_,_,hPath⟩ := hZ
  filter_upwards [hMono,hPath] with w hm hPath'
  intro b
  let f (s : NNReal) : ℝ := (Z s w).1
  let g (s : NNReal) : ℝ := (Z s w).2
  have hf : Monotone f := fun _ _ ht => NNReal.coe_le_coe.mpr (hm.1 ht)
  have hg : Monotone g := fun _ _ ht => NNReal.coe_le_coe.mpr (hm.2 ht)
  have hfR (s : NNReal) : ContinuousWithinAt f (Ici s) s :=
    NNReal.continuous_coe.continuousAt.comp_continuousWithinAt
      (continuous_fst.continuousAt.comp_continuousWithinAt (hPath' s).1)
  have hgR (s : NNReal) : ContinuousWithinAt g (Ici s) s :=
    NNReal.continuous_coe.continuousAt.comp_continuousWithinAt
      (continuous_snd.continuousAt.comp_continuousWithinAt (hPath' s).1)
  obtain ⟨hfM,_,hfC,hfL⟩ := constantExtensionOfPrefixPreservesBivariateCrossingInputsV1
    f (Function.leftLim f) b (hf.monotoneOn (Iic b)) (fun s _ => hfR s) (fun s _ _ => hf.tendsto_leftLim s)
  obtain ⟨hgM,hg0,hgC,hgL⟩ := constantExtensionOfPrefixPreservesBivariateCrossingInputsV1
    g (Function.leftLim g) b (hg.monotoneOn (Iic b)) (fun s _ => hgR s) (fun s _ _ => hg.tendsto_leftLim s)
  exact ⟨hfM,hgM,hg0.trans (by simp [g,hZero w]),hfC,hgC,
    fun s hs hsb => ⟨hfL s hs hsb,hgL s hs hsb⟩⟩
