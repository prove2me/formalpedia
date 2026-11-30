-- Prove2me | solution 1 for GlobalTheory.GKModule.starProjection_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:25:11.855532+00:00
-- url     : https://prove2.me/submissions/990d70ae-4fce-4e94-bb3c-a0505acfa2e3

import Mathlib
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsAdmissibleSubOfFiniteDimensional
import Theorems.hex_6c.hex_3b.Thm_GlobalTheory_GKModule_mem_UJset_of_mem_Kset
import Theorems.hex_45.hex_b0.Thm_GlobalTheory_GKModule_conjTranspose_mem_UJset_of_mem_Kset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta Matrix
open GlobalTheory.SmoothGlob (lieSet)
open scoped ContDiff
open GlobalTheory GlobalTheory.GKModule
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.GKModule
theorem _root_.solution {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hU : IsURepOn (UJset ε) σ) {W : Submodule ℂ H} [W.HasOrthogonalProjection]
    (hW : ∀ g ∈ UJset ε, ∀ w ∈ W, σ g w ∈ W) {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (x : H) :
    W.starProjection (σ k x) = σ k (W.starProjection x) := by
  have hk1 := mem_UJset_of_mem_Kset hk
  have hk2 := conjTranspose_mem_UJset_of_mem_Kset hk
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hW k hk1 _ (W.starProjection_apply_mem x))
    fun w hw => ?_
  have h1 : σ k (σ kᴴ w) = w := by
    have := hU.1.2 k hk1 kᴴ hk2
    rw [show k * kᴴ = 1 from Matrix.mem_unitaryGroup_iff.1 hk.1, hU.1.1] at this
    exact (congrArg (fun A : H →L[ℂ] H => A w) this).symm
  let L : H →ₗᵢ[ℂ] H := ⟨(σ k : H →ₗ[ℂ] H), hU.2.1 k hk1⟩
  have h2 := L.inner_map_map (x - W.starProjection x) (σ kᴴ w)
  rw [W.starProjection_inner_eq_zero x _ (hW _ hk2 w hw)] at h2
  change inner ℂ (σ k (x - W.starProjection x)) (σ k (σ kᴴ w)) = 0 at h2
  rwa [h1, map_sub] at h2
end GlobalTheory.GKModule
