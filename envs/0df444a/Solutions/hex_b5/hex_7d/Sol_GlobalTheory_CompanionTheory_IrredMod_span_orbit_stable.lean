-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IrredMod.span_orbit_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:30:39.39107+00:00
-- url     : https://prove2.me/submissions/f73722d8-98a5-42ac-8bd7-1fd7c6972389

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_36.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFiniteStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_17.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleCuspidalFormL2Mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IrredMod
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {K : Type*} [Group K]
namespace GlobalTheory.CompanionTheory.IrredMod
theorem _root_.solution (π : K →* (X →L[ℂ] X)) (F : X) (g : K) :
    ∀ v ∈ Submodule.span ℂ (Set.range fun k => π k F), π g v ∈ Submodule.span ℂ (Set.range fun k => π k F) := by
  intro v hv
  have : Submodule.span ℂ (Set.range fun k => π k F) ≤
      (Submodule.span ℂ (Set.range fun k => π k F)).comap (π g : X →ₗ[ℂ] X) :=
    Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨g * k, show π (g * k) F = π g (π k F) by rw [map_mul]; rfl⟩)
  exact this hv
end GlobalTheory.CompanionTheory.IrredMod
