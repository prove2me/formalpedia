-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.map_integral_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:56.420554+00:00
-- url     : https://prove2.me/submissions/58cd5154-26c7-4c4b-8789-1bee261b7f61

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_54.hex_a4.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SigmaFiniteQuotients_Exists
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_67.hex_a1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ParametricIntegralSmoothness_IntCommute
import Theorems.hex_f8.hex_ec.Thm_CompanionTheory_D_Upq_Sm_integrable_csmul
import Theorems.hex_61.hex_a2.Thm_CompanionTheory_D_Upq_Sm_dsW_integral
import Theorems.hex_b3.hex_05.Thm_CompanionTheory_D_Upq_Sm_IsSm_add
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_81.hex_b8.Thm_CompanionTheory_D_Upq_Sm_IsSm_sub
import Theorems.hex_ee.hex_b4.Thm_CompanionTheory_D_Upq_Sm_IsSm_zero
import Theorems.hex_9b.hex_f4.Thm_CompanionTheory_D_Upq_Sm_SmOn_add
import Theorems.hex_26.hex_79.Thm_CompanionTheory_D_Upq_Sm_continuous_orbit
import Theorems.hex_47.hex_23.Thm_CompanionTheory_D_Upq_Sm_dsW_add
import Theorems.hex_3c.hex_15.Thm_CompanionTheory_D_Upq_Sm_dsW_smul
import Theorems.hex_6d.hex_6d.Thm_CompanionTheory_D_Upq_Sm_integral_mem_of_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold Convolution
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Sm
open PI CompanionTheory.D.Upq.ModEx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  {G : Set (Mat n)} {σ : Mat n → (H →L[ℂ] H)} {hG : IsMatGroup G}
variable {μ : Measure (MG G hG)} [IsFiniteMeasureOnCompacts μ] {φ : MG G hG → ℂ}
namespace CompanionTheory.D.Upq.Sm
theorem _root_.solution (h : RepOn G σ) {v : H} (hv : IsSm G σ v) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hy : IsSm G σ (∫ g, φ g • σ g.mat v ∂μ)) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {B : H → V}
    (hadd : ∀ x, IsSm G σ x → ∀ y, IsSm G σ y → B (x + y) = B x + B y)
    (hsmul : ∀ (a : ℂ) x, IsSm G σ x → B (a • x) = a • B x) {ι : Type} [Fintype ι]
    {W : ι → List (Mat n)} (hW : ∀ i, LieW G (W i)) {C : ℝ}
    (hB : ∀ x, IsSm G σ x → ‖B x‖ ≤ C * ∑ i, ‖dsW σ (W i) x‖) :
    B (∫ g, φ g • σ g.mat v ∂μ) = ∫ g, φ g • B (σ g.mat v) ∂μ := by
  let J : H → ι → H := fun v i => dsW σ (W i) v
  let S₀ : Submodule ℂ ((ι → H) × V) :=
    { carrier := {q | ∃ x, IsSm G σ x ∧ q = (J x, B x)}
      add_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a + b, ha.add hb, Prod.ext (funext fun i => (dsW_add h ha hb (hW i)).symm)
          (hadd a ha b hb).symm⟩
      zero_mem' := ⟨0, IsSm.zero, Prod.ext (funext fun i => by
          simpa using (dsW_smul h (IsSm.zero (G := G) (σ := σ)) 0 (hW i)).symm) (by
          simpa using (hsmul 0 0 IsSm.zero).symm)⟩
      smul_mem' := by
        rintro c _ ⟨a, ha, rfl⟩
        exact ⟨c • a, ha.smul c, Prod.ext (funext fun i => (dsW_smul h ha c (hW i)).symm)
          (hsmul c a ha).symm⟩ }
  have hbd : ∀ q ∈ S₀.topologicalClosure, ‖q.2‖ ≤ C * ∑ i, ‖q.1 i‖ := fun q hq =>
    closure_minimal (t := {q : (ι → H) × V | ‖q.2‖ ≤ C * ∑ i, ‖q.1 i‖})
      (by rintro _ ⟨a, ha, rfl⟩; exact hB a ha) (isClosed_le (by fun_prop) (by fun_prop)) hq
  have hJc : Continuous fun g : MG G hG => J (σ g.mat v) :=
    continuous_pi fun i => continuous_orbit h hv (hW i)
  have hBc : Continuous fun g : MG G hG => B (σ g.mat v) := by
    refine continuous_iff_continuousAt.2 fun g₀ => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hT : Continuous fun g : MG G hG =>
        C * ∑ i, ‖dsW σ (W i) (σ g.mat v) - dsW σ (W i) (σ g₀.mat v)‖ :=
      continuous_const.mul (continuous_finset_sum _ fun i _ =>
        ((continuous_orbit h hv (hW i)).sub continuous_const).norm)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun g => ?_) (by simpa using hT.tendsto g₀)
    exact hbd ((J (σ g.mat v), B (σ g.mat v)) - (J (σ g₀.mat v), B (σ g₀.mat v)))
      (S₀.le_topologicalClosure
        (sub_mem ⟨_, hv.apply h g.mem, rfl⟩ ⟨_, hv.apply h g₀.mem, rfl⟩))
  have hi1 := integrable_csmul (μ := μ) hφ hc hJc
  have hi2 := integrable_csmul (μ := μ) hφ hc hBc
  have h1 : ∫ g, φ g • (J (σ g.mat v), B (σ g.mat v)) ∂μ ∈ S₀.topologicalClosure :=
    integral_mem_of_isClosed _ S₀.isClosed_topologicalClosure fun g =>
      Submodule.smul_mem _ _ (S₀.le_topologicalClosure ⟨_, hv.apply h g.mem, rfl⟩)
  simp only [Prod.smul_mk] at h1
  rw [integral_pair hi1 hi2] at h1
  have h2 : ∫ g, φ g • J (σ g.mat v) ∂μ = J (∫ g, φ g • σ g.mat v ∂μ) := by
    ext1 i
    have := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => H) i).integral_comp_comm hi1
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply] at this
    rw [← this]
    exact (dsW_integral h hv hφ hc (hW i)).symm
  rw [h2] at h1
  have h3 := hbd _ (sub_mem (S₀.le_topologicalClosure ⟨_, hy, rfl⟩) h1)
  simpa [sub_eq_zero] using h3
end CompanionTheory.D.Upq.Sm
