-- Prove2me | solution 1 for Kyprianou.Ch05.indexOneBadEventUpperV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:02:43.479296+00:00
-- url     : https://prove2.me/submissions/43e82af7-0af4-491d-a5cf-9808df217957

import Theorems.hex_01.hex_88.Thm_Kyprianou_Ch05_largeOvershootProbabilityUpperV1
import Theorems.hex_49.hex_98.Thm_Kyprianou_Ch05_strictPassageLowerBarrierSameTimeAEV1
import Theorems.hex_c3.hex_1e.Thm_Kyprianou_Ch05_unkilledFinitePassageBoundaryAEV1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Index-one bad crossing events are bounded by overshoot events at two barriers. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (d : Real) (Pi : Measure Real) (Phi : Real → Real) (U : Real → Measure Real)
    (hKilled : IsKilledSubordinator P Y death 0)
    (hTriplet : IsKilledLaplaceTriplet 0 d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hLeft : IsLeftLimitVersion P Y Yleft) (hPotential : IsKilledPotentialFamily P Y death U)
    (x e δ : Real) (hx : 0 < x) (he : 0 < e) (hd : 0 < δ) (hd1 : δ < 1) (hde : δ < e)
    (hU : ∀ b : Real, 0 < b → (U 0) (Icc 0 b) < ⊤)
    (hPi : ∀ r : Real, 0 < r → Pi (Ioi r) < ⊤) :
    (P {w : Omega | PassageFinite Y death x w ∧
      (|Yleft (passageFiniteTime Y death x w) w / x - 1| > e ∨
        passageOvershoot Y death x w / x > e)}).toReal ≤
      ((U 0) (Icc 0 x)).toReal*(Pi (Ioi (e*x))).toReal +
      ((U 0) (Icc 0 ((1-δ)*x))).toReal*(Pi (Ioi ((δ/2)*x))).toReal := by
  let y := (1-δ)*x
  let r := (δ/2)*x
  have hy : 0 < y := mul_pos (sub_pos.mpr hd1) hx
  have hyx : y < x := by dsimp [y]; nlinarith [mul_pos hd hx]
  have hr : 0 < r := mul_pos (by positivity) hx
  let E : Set Omega := {w : Omega | PassageFinite Y death x w ∧
      (|Yleft (passageFiniteTime Y death x w) w / x - 1| > e ∨
        passageOvershoot Y death x w / x > e)}
  let A : Set Omega := {w | PassageFinite Y death x w ∧ e*x < passageOvershoot Y death x w}
  let B : Set Omega := {w | PassageFinite Y death y w ∧ r < passageOvershoot Y death y w}
  have hBoundary := unkilledFinitePassageBoundaryAEV1 P Y Yleft death hKilled hLeft x hx
  have hShift := strictPassageLowerBarrierSameTimeAEV1 P Y Yleft death hKilled hLeft x y hx hyx
  have hsub : ∀ᵐ w ∂P, w ∈ E → w ∈ (A ∪ B : Set Omega) := by
    filter_upwards [hBoundary,hShift] with w hw hs hE
    have hb := hw hE.1
    rcases hE.2 with hbad | hbig
    · right
      have hle : Yleft (passageFiniteTime Y death x w) w / x ≤ 1 :=
        (div_le_iff₀ hx).mpr (by simpa using hb.2.2.2)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hbad
      have hpre : Yleft (passageFiniteTime Y death x w) w ≤ y := by
        have hh : Yleft (passageFiniteTime Y death x w) w / x < 1-e := by linarith
        have h' := (div_lt_iff₀ hx).mp hh
        dsimp [y]
        exact h'.le.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hde.le 1) hx.le)
      obtain ⟨hf,ht⟩ := hs hE.1 hpre
      refine ⟨hf,?_⟩
      unfold passageOvershoot
      rw [ht]
      dsimp [r,y]
      nlinarith [hb.2.1,mul_pos hd hx]
    · left
      exact ⟨hE.1,(lt_div_iff₀ hx).mp hbig⟩
  have hmeasure := (measure_mono_ae hsub).trans (measure_union_le A B)
  have h1 := largeOvershootProbabilityUpperV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hLeft hPotential x (e*x) hx (mul_pos he hx)
    (hU x hx) (hPi _ (mul_pos he hx))
  have h2 := largeOvershootProbabilityUpperV1 P Y Yleft death d Pi Phi U
    hKilled hTriplet hLaplaceLaw hLeft hPotential y r hy hr (hU y hy) (hPi r hr)
  calc
    (P E).toReal ≤ (P A+P B).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) hmeasure
    _ = (P A).toReal+(P B).toReal :=
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ _ := add_le_add h1 h2
