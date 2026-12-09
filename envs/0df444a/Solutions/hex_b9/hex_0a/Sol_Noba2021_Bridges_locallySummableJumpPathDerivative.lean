-- Prove2me | solution 1 for Noba2021.Bridges.locallySummableJumpPathDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:41:12.579734+00:00
-- url     : https://prove2.me/submissions/5e18fb76-f50f-4a69-a541-df66ba6fc516

import Theorems.hex_ac.hex_e1.Thm_Noba2021_Bridges_pureJumpCumulativeHasDerivativeZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (X g : ℝ≥0 → ℝ) (b : ℝ)
    (hg : ∀ T : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) T => |g s|))
    (hX : ∀ T : ℝ≥0, X T=b*(T:ℝ)+∑' s : Ioc (0:ℝ≥0) T,g s) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (0:ℝ) 1),
      HasDerivAt (fun t => X (Real.toNNReal t)) b t := by
  classical
  let S := Ioc (0:ℝ≥0) 2
  let G (t : ℝ) := ∑' s : S, if (s.1:ℝ)≤t then g s else 0
  have he (t : ℝ) (ht : t∈Ioo (0:ℝ) 2) : X (Real.toNNReal t)=b*t+G t := by
    let T := Real.toNNReal t
    have hT : (T:ℝ)=t := Real.coe_toNNReal _ ht.1.le
    have hT₂ : T≤2 := by exact_mod_cast (show (T:ℝ)≤2 by rw [hT]; exact ht.2.le)
    let A : Set S := {s | (s.1:ℝ)≤t}
    let e : Ioc (0:ℝ≥0) T ≃ A :=
      { toFun := fun s => ⟨⟨s.1,⟨s.2.1,s.2.2.trans hT₂⟩⟩,by
          change (s.1:ℝ)≤t
          rw [← hT]
          exact_mod_cast s.2.2⟩
        invFun := fun s => ⟨s.1.1,⟨s.1.2.1,by
          have hs : (s.1.1:ℝ)≤t := s.2
          rw [← hT] at hs
          exact_mod_cast hs⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hG : G t=∑' s : Ioc (0:ℝ≥0) T,g s := by
      have hh := e.tsum_eq (fun s : A => g s.1.1)
      change (∑' s : Ioc (0:ℝ≥0) T,g s)=∑' s : A,g s.1.1 at hh
      have hA := tsum_subtype A (fun s : S => g s.1)
      change (∑' s : A,g s.1.1)=G t at hA
      exact hA.symm.trans hh.symm
    rw [hG]
    change X T=b*t+∑' s : Ioc (0:ℝ≥0) T,g s
    rw [← hT]
    exact hX T
  have hG : ∀ᵐ t ∂(volume : Measure ℝ), HasDerivAt G 0 t :=
    Noba2021.Bridges.pureJumpCumulativeHasDerivativeZero (fun s : S => (s.1:ℝ))
      (fun s : S => g s) (hg 2)
  filter_upwards [ae_mono Measure.restrict_le_self hG,
    ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with t ht ht'
  have H : HasDerivAt (fun x : ℝ => b*x+G x) b t := by
    simpa only [mul_one,add_zero,Pi.add_def,id_eq] using ((hasDerivAt_id t).const_mul b).add ht
  have hT : t∈Ioo (0:ℝ) 2 := ⟨ht'.1,ht'.2.trans (by norm_num)⟩
  apply H.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hT] with u hu
  exact he u hu
