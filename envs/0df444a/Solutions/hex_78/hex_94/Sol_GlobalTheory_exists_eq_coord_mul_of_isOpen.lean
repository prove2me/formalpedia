-- Prove2me | solution 1 for GlobalTheory.exists_eq_coord_mul_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:05:59.19347+00:00
-- url     : https://prove2.me/submissions/05cd6ed7-8409-4528-be54-6cf984b03156

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_ee.hex_7b.Thm_GlobalTheory_HasLogGrowth_sub
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_03.hex_84.Thm_GlobalTheory_IsLogBoundedScalar_mono
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_95.hex_d9.Thm_GlobalTheory_IsLogBounded_mono
import Theorems.hex_54.hex_3e.Thm_GlobalTheory_exists_eq_coord_mul_of_vanishing
import Theorems.hex_03.hex_00.Thm_GlobalTheory_update_mem_polydisc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology
variable {ι : Type*} [Fintype ι] {S : Finset ι} {U : Set (ι → ℂ)}
namespace GlobalTheory
theorem _root_.solution (hU : IsOpen U) {f : (ι → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f U) (i : ι) (h0 : ∀ z ∈ U, z i = 0 → f z = 0) :
    ∃ g : (ι → ℂ) → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, f z = z i * g z := by
  classical
  have loc : ∀ a ∈ U, a i = 0 → ∃ ε > 0, ∃ G : (ι → ℂ) → ℂ, Metric.ball a ε ⊆ U ∧
      DifferentiableOn ℂ G (Metric.ball a ε) ∧ ∀ z ∈ Metric.ball a ε, f z = z i * G z := by
    intro a ha hai
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
    have hpoly : (univ.pi fun _ : ι => Metric.ball (0 : ℂ) ε) = Metric.ball (0 : ι → ℂ) ε :=
      (ball_pi (0 : ι → ℂ) hε).symm
    have hmem : ∀ y ∈ Metric.ball (0 : ι → ℂ) ε, a + y ∈ Metric.ball a ε := by
      intro y hy
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hF : DifferentiableOn ℂ (fun y => f (a + y))
        (univ.pi fun _ : ι => Metric.ball (0 : ℂ) ε) := by
      rw [hpoly]
      exact hf.comp ((differentiableOn_const a).add differentiableOn_id) fun y hy => hball (hmem y hy)
    have hF0 : ∀ y ∈ univ.pi fun _ : ι => Metric.ball (0 : ℂ) ε, f (a + update y i 0) = 0 := by
      intro y hy
      have hy' : update y i 0 ∈ univ.pi fun _ : ι => Metric.ball (0 : ℂ) ε :=
        update_mem_polydisc hy (Metric.mem_ball_self hε)
      rw [hpoly] at hy'
      refine h0 _ (hball (hmem _ hy')) ?_
      simp [hai]
    obtain ⟨G, hG, hfG⟩ := exists_eq_coord_mul_of_vanishing hF i hF0
    refine ⟨ε, hε, fun z => G (z - a), hball, ?_, ?_⟩
    · rw [hpoly] at hG
      refine hG.comp (differentiableOn_id.sub (differentiableOn_const a)) fun z hz => ?_
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    · intro z hz
      have hz' : z - a ∈ univ.pi fun _ : ι => Metric.ball (0 : ℂ) ε := by
        rw [hpoly]; simpa [Metric.mem_ball, dist_eq_norm] using hz
      simpa [hai] using hfG (z - a) hz'
  let g : (ι → ℂ) → ℂ := fun z =>
    if z i = 0 then deriv (fun t => f (update z i t)) 0 else f z / z i
  have hgG : ∀ a ∈ U, a i = 0 → ∃ ε > 0, ∃ G : (ι → ℂ) → ℂ,
      DifferentiableOn ℂ G (Metric.ball a ε) ∧ ∀ z ∈ Metric.ball a ε, g z = G z := by
    intro a ha hai
    obtain ⟨ε, hε, G, -, hG, hfG⟩ := loc a ha hai
    refine ⟨ε, hε, G, hG, fun z hz => ?_⟩
    by_cases hzi : z i = 0
    · simp only [g, hzi, if_true]
      have hGz : DifferentiableAt ℂ G z := hG.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
      have hu : HasDerivAt (update z i) (Pi.single i (1 : ℂ)) 0 := hasDerivAt_update z i 0
      have hz0 : update z i 0 = z := by rw [← hzi]; exact update_eq_self i z
      have hGz' : HasFDerivAt G (fderiv ℂ G z) (update z i 0) := by
        rw [hz0]; exact hGz.hasFDerivAt
      have hk : HasDerivAt (fun t => G (update z i t)) (fderiv ℂ G z (Pi.single i 1)) 0 :=
        hGz'.comp_hasDerivAt 0 hu
      have hprod : HasDerivAt (fun t => t * G (update z i t))
          (1 * G (update z i 0) + 0 * fderiv ℂ G z (Pi.single i 1)) 0 :=
        (hasDerivAt_id' (0 : ℂ)).mul hk
      have hev : (fun t => f (update z i t)) =ᶠ[𝓝 0] fun t => t * G (update z i t) := by
        have hm : update z i ⁻¹' Metric.ball a ε ∈ 𝓝 (0 : ℂ) :=
          hu.continuousAt.preimage_mem_nhds (by rw [hz0]; exact Metric.isOpen_ball.mem_nhds hz)
        filter_upwards [hm] with t ht
        rw [hfG _ ht]
        simp
      rw [hev.deriv_eq, hprod.deriv]
      simp [hz0]
    · simp only [g, hzi, if_false]
      rw [hfG z hz]
      field_simp
  refine ⟨g, ?_, ?_⟩
  · intro a ha
    by_cases hai : a i = 0
    · obtain ⟨ε, hε, G, hG, hgG'⟩ := hgG a ha hai
      have hGa : DifferentiableAt ℂ G a := hG.differentiableAt (Metric.ball_mem_nhds a hε)
      have hev : g =ᶠ[𝓝 a] G := Filter.eventually_of_mem (Metric.ball_mem_nhds a hε) hgG'
      exact (hGa.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hne : ∀ᶠ z in 𝓝 a, z i ≠ 0 := (continuous_apply i).continuousAt.eventually_ne hai
      have hfa : DifferentiableAt ℂ f a := hf.differentiableAt (hU.mem_nhds ha)
      have hci : DifferentiableAt ℂ (fun z : ι → ℂ => z i) a := by fun_prop
      have hq : DifferentiableAt ℂ (fun z => f z * (z i)⁻¹) a := hfa.mul (hci.inv hai)
      have hev : g =ᶠ[𝓝 a] fun z => f z * (z i)⁻¹ := hne.mono fun z hz => by
        simp only [g, hz, if_false, div_eq_mul_inv]
      exact (hq.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro z hz
    by_cases hzi : z i = 0
    · rw [h0 z hz hzi, hzi, zero_mul]
    · simp only [g, hzi, if_false]
      field_simp
end GlobalTheory
