-- Prove2me | solution 1 for CompanionTheory.D.Upq.Sm.dsW_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:36:26.902617+00:00
-- url     : https://prove2.me/submissions/6caf8fa8-752a-4a66-9ebd-399d9ae4fcd3

import Mathlib
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_54.hex_a4.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SigmaFiniteQuotients_Exists
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_67.hex_a1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_ParametricIntegralSmoothness_IntCommute
import Theorems.hex_f8.hex_ec.Thm_CompanionTheory_D_Upq_Sm_integrable_csmul
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_3f.hex_e2.Thm_CompanionTheory_D_Upq_Sm_IsSm_hasDerivAt
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_26.hex_79.Thm_CompanionTheory_D_Upq_Sm_continuous_orbit
import Theorems.hex_1b.hex_60.Thm_CompanionTheory_D_Upq_Sm_dsW_cons
import Theorems.hex_ac.hex_b2.Thm_CompanionTheory_D_Upq_Sm_hasDerivAt_integral_cpt
import Theorems.hex_e0.hex_9f.Thm_P2M_CompanionTheory_D_Upq_Sm_continuous_orbit__18ceb79e4f38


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
    (hc : HasCompactSupport φ) : ∀ {W : List (Mat n)}, LieW G W →
    dsW σ W (∫ g, φ g • σ g.mat v ∂μ) = ∫ g, φ g • dsW σ W (σ g.mat v) ∂μ
  | [], _ => rfl
  | X :: W, hXW => by
    have hW : LieW G W := fun Y hY => hXW Y (List.mem_cons_of_mem _ hY)
    have hX := hXW X List.mem_cons_self
    rw [dsW_cons, solution h hv hφ hc hW]
    have e : ∀ t, σ (ex X t) (∫ g, φ g • dsW σ W (σ g.mat v) ∂μ) =
        ∫ g, φ g • σ (ex X t) (dsW σ W (σ g.mat v)) ∂μ := fun t => by
      rw [← (σ (ex X t)).integral_comp_comm (integrable_csmul hφ hc (continuous_orbit h hv hW))]
      simp only [map_smul]
    have := hasDerivAt_integral_cpt (μ := μ)
      (F := fun t g => φ g • σ (ex X t) (dsW σ W (σ g.mat v)))
      (F' := fun t g => φ g • σ (ex X t) (dsW σ (X :: W) (σ g.mat v)))
      (fun t => hφ.smul ((continuous_orbit₂ h hv hW hX).comp (Continuous.prodMk_right t)))
      ((hφ.comp continuous_snd).smul (continuous_orbit₂ h hv hXW hX))
      (fun t a => (((hv.apply h a.mem).dsW h hW).hasDerivAt h hX t).fun_const_smul _)
      hc.isCompact
      (fun a ha => by rw [image_eq_zero_of_notMem_tsupport ha, zero_smul])
      (fun t _ a ha => by rw [image_eq_zero_of_notMem_tsupport ha, zero_smul])
    unfold ds
    simp_rw [e]
    rw [this.deriv]
    simp [ex_zero, h.map_one]
end CompanionTheory.D.Upq.Sm
