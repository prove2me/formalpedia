-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialCreepingMomentZeroOfRightFlatV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:39:44.100136+00:00
-- url     : https://prove2.me/submissions/c092a91c-61fa-4a71-9086-5785b9a3ca8e

import Mathlib
import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05 Classical

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → ℝ)
    (death : Omega → WithTop NNReal)
    (hm : ∀ᵐ w ∂P, Monotone (fun t => Y t w))
    (hflat : ∀ᵐ w ∂P, ∀ t : NNReal, ∃ u : NNReal, t < u ∧ Y u w = Y t w)
    (alpha x : ℝ) :
    exponentialCreepingMoment P Y death alpha x = 0 := by
  classical
  unfold exponentialCreepingMoment
  have he : (fun w : Omega =>
      if PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0
      then Real.exp (-alpha * (passageFiniteTime Y death x w : ℝ))
      else 0) =ᵐ[P] fun _ => 0 := by
    filter_upwards [hm, hflat] with w hw hf
    apply if_neg
    rintro ⟨hfin, hzero⟩
    let t := passageFiniteTime Y death x w
    have ht : (t : WithTop NNReal) = strictUpcrossing Y death x w := by
      unfold t passageFiniteTime
      have hn : strictUpcrossing Y death x w ≠ ⊤ := hfin
      cases h : strictUpcrossing Y death x w with
      | top => exact (hn h).elim
      | coe a => rfl
    have hy : Y t w = x := sub_eq_zero.mp hzero
    obtain ⟨u, htu, hu⟩ := hf t
    have hlow : (u : WithTop NNReal) ≤ strictUpcrossing Y death x w := by
      unfold strictUpcrossing
      apply le_sInf
      rintro _ ⟨s, hs, rfl⟩
      apply WithTop.coe_le_coe.mpr
      by_contra! h
      have hh : Y s w ≤ Y u w := hw h.le
      rw [hu, hy] at hh
      exact (not_lt_of_ge hh) hs.2.2
    rw [← ht] at hlow
    exact (not_le_of_gt htu) (WithTop.coe_le_coe.mp hlow)
  rw [integral_congr_ae he]
  simp
