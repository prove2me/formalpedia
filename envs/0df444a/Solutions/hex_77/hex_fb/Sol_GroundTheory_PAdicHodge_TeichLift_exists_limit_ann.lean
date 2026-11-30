-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_limit_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:48:35.163342+00:00
-- url     : https://prove2.me/submissions/7f868601-c1cb-4572-8868-7b2a74691c16

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_0d.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annNorm
import Theorems.hex_b0.hex_13.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_zero
import Theorems.hex_c2.hex_2e.Thm_GroundTheory_PAdicHodge_TeichLift_dist_ann
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {z : ℕ → T.Ann ρ0 σ0}
    (h : ∀ ε > 0, ∃ J₀ : ℕ, ∀ J ≥ J₀, ∀ K ≥ J₀, T.annNorm ρ0 σ0 (annIn ρ0 σ0) (z J - z K) ≤ ε ∧
      T.annNorm ρ0 σ0 (annOut ρ0 σ0) (z J - z K) ≤ ε) :
    ∃ x : T.Ann ρ0 σ0, ∀ r : AnnRad ρ0 σ0, Tendsto (fun J => T.annNorm ρ0 σ0 r (z J - x)) atTop (𝓝 0) := by
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨J₀, hJ₀⟩ := h (ε / 2) (half_pos hε)
    refine ⟨J₀, fun J hJ => ?_⟩
    rw [dist_ann]
    obtain ⟨h1, h2⟩ := hJ₀ J hJ J₀ le_rfl
    exact lt_of_le_of_lt (max_le h1 h2) (half_lt_self hε)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun r => ?_⟩
  have h0 : Tendsto (fun J => T.annNorm ρ0 σ0 r (z J - x)) atTop (𝓝 (T.annNorm ρ0 σ0 r (x - x))) :=
    ((T.continuous_annNorm r).tendsto _).comp (hx.sub tendsto_const_nhds)
  rwa [sub_self, annNorm_zero] at h0
end GroundTheory.PAdicHodge.TeichLift
