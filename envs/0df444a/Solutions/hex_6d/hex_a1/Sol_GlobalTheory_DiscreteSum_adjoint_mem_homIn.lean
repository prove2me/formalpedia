-- Prove2me | solution 1 for GlobalTheory.DiscreteSum.adjoint_mem_homIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:23:43.746488+00:00
-- url     : https://prove2.me/submissions/7616db0c-68a8-4c09-b6a2-df8461972825

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_f2.hex_0a.Thm_GlobalTheory_OpTrace_IsUnitaryRep_inner_apply_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult Filter ContinuousLinearMap Module.End
open scoped InnerProductSpace Topology
open GlobalTheory GlobalTheory.DiscreteSum
variable {G K H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ρ : G →* (K →L[ℂ] K)} {π : G →* (H →L[ℂ] H)} {W : Submodule ℂ K}
namespace GlobalTheory.DiscreteSum
theorem _root_.solution [CompleteSpace H] (hπ : IsUnitaryRep π) (hρ : IsUnitaryRep ρ) {T : H →L[ℂ] K}
    (hT : T ∈ homIn π ρ ⊤) : adjoint T ∈ homIn ρ π ⊤ :=
  mem_homIn_top.2 fun g x => ext_inner_left ℂ fun y => by
    rw [adjoint_inner_right, ← inv_inv g, ← hρ.inner_apply_left, ← hπ.inner_apply_left, adjoint_inner_right,
      hT.2]
end GlobalTheory.DiscreteSum
