-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RestT.adjoint_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:25:09.482621+00:00
-- url     : https://prove2.me/submissions/53290f99-9df4-478a-86de-f1e8959a99ad

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AutMult
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {G X H : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {δ : G →* (X →L[ℂ] X)} {ρ : G →* (H →L[ℂ] H)} {A : X → X → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.RestT
theorem _root_.solution [CompleteSpace H] (hδ : IsIrrUnitary δ) (hρ : IsUnitaryRep ρ) {T : X →L[ℂ] H}
    (hT : T ∈ homIn δ ρ ⊤) (g : G) (v : H) :
    have := hδ.complete
    ContinuousLinearMap.adjoint T (ρ g v) = δ g (ContinuousLinearMap.adjoint T v) := by
  have := hδ.complete
  refine ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inv_inv g, ← hδ.unitary.inner_apply_left,
    ContinuousLinearMap.adjoint_inner_right, ← hρ.inner_apply_left, (mem_homIn_top.1 hT) g⁻¹ u]
end GlobalTheory.CompanionTheory.RestT
