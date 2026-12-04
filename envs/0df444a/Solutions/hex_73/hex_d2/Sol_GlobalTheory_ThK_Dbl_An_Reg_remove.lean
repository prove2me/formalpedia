-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.An.Reg.remove
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:21.364903+00:00
-- url     : https://prove2.me/submissions/20161e58-093a-4dba-b174-2f7652ed288d

import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Theorems.hex_81.hex_60.Thm_GlobalTheory_ThK_Dbl_An_Reg_contAt
import Theorems.hex_2c.hex_40.Thm_GlobalTheory_ThK_Dbl_An_Reg_punct
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_cd.hex_67.Thm_GlobalTheory_LFun_Bounded_differentiableOn
import Theorems.hex_13.hex_67.Thm_GlobalTheory_ThK_Dbl_contAt_of_sphere


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.An
open Filter Topology Metric
open scoped BoundedContinuousFunction
variable {X : Type} {h : X → ℝ}
variable [TopologicalSpace X] {g g' : ℂ → X → ℂ} {S S' : Set ℂ} {s₀ : ℂ}
namespace GlobalTheory.ThK.Dbl.An
namespace Reg
theorem _root_.solution (h1 : ∀ x, 1 ≤ h x) {k : ℕ} (a : Reg h g' s₀) (e : ∀ᶠ s in 𝓝[≠] s₀, ∀ x, g' s x = (s - s₀) ^ k * g s x)
    (hS : S ∈ 𝓝 s₀) (hd : ∀ x, DifferentiableOn ℂ (g · x) S) : Reg h g s₀ := by
  obtain ⟨S', hS', b⟩ := id a
  obtain ⟨ρ, ρ0, hρ⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (inter_mem hS hS') (eventually_nhdsWithin_iff.1 (e.and (a.punct h1 e))))
  have dc : ∀ x, DiffContOnCl ℂ (g · x) (ball s₀ ρ) := fun x => (hd x).diffContOnCl_ball fun z hz => (hρ hz).1.1
  have sp : ∀ z ∈ sphere s₀ ρ, z ≠ s₀ := fun z hz => ne_of_mem_sphere hz ρ0.ne'
  obtain ⟨C, N, hC⟩ := b.grow
  refine ⟨_, ball_mem_nhds s₀ ρ0, fun x => (dc x).differentiableOn, fun y hy => ContinuousAt.continuousWithinAt ?_, C / ρ ^ k, N,
    fun z hz x => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (dc x) (fun w hw => ?_) (subset_closure hz)⟩
  · by_cases e0 : y.1 = s₀
    · rw [show y = (s₀, y.2) from Prod.ext e0 rfl]
      exact contAt_of_sphere ρ0 dc (fun z hz => (((hρ (sphere_subset_closedBall hz.1)).2 (sp _ hz.1)).2.contAt z.2).continuousWithinAt) _
    · exact ((hρ (ball_subset_closedBall hy.1)).2 e0).2.contAt y.2
  · rw [frontier_ball _ ρ0.ne'] at hw
    have c := hρ (sphere_subset_closedBall hw)
    have := hC w c.1.2 x
    rw [(c.2 (sp w hw)).1, norm_mul, norm_pow, mem_sphere_iff_norm.1 hw] at this
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos ρ0 k)]
    exact this
end Reg
end GlobalTheory.ThK.Dbl.An
