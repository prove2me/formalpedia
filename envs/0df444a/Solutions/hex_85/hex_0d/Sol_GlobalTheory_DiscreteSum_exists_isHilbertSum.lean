-- Prove2me | solution 1 for GlobalTheory.DiscreteSum.exists_isHilbertSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:23:47.447983+00:00
-- url     : https://prove2.me/submissions/a125497a-a279-4bcc-9d57-b9e395a6fd92

import Mathlib
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2a.hex_39.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_completeSpace
import Theorems.hex_84.hex_9d.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_orthogonal
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution (hρ : IsUnitaryRep ρ) (h : ∀ W, IsSubrep ρ W → W ≠ ⊥ → ∃ X ≤ W, IsIrredSubrep ρ X) :
    ∃ (ι : Type) (W : ι → Submodule ℂ K), (∀ i, IsIrredSubrep ρ (W i)) ∧
      IsHilbertSum ℂ (fun i => W i) fun i => (W i).subtypeₗᵢ := by
  obtain ⟨S, hS⟩ := zorn_subset {S : Set (Submodule ℂ K) | (∀ X ∈ S, IsIrredSubrep ρ X) ∧ S.Pairwise (· ⟂ ·)}
    fun c hc hch => ⟨⋃₀ c, ⟨fun X ⟨S, hS, hX⟩ => (hc hS).1 X hX,
      (Set.pairwise_sUnion hch.directedOn).2 fun S hS => (hc hS).2⟩, fun S hS => Set.subset_sUnion_of_mem hS⟩
  have : ∀ i : S, CompleteSpace i.1 := fun i => (hS.prop.1 i i.2).1.completeSpace
  refine ⟨S, Subtype.val, fun i => hS.prop.1 i i.2, .mkInternal _
    (OrthogonalFamily.of_pairwise fun i j hij => hS.prop.2 i.2 j.2 (Subtype.val_injective.ne hij)) ?_⟩
  rw [← sSup_eq_iSup', top_le_iff, ← Submodule.orthogonal_eq_bot_iff]
  by_contra h0
  obtain ⟨X, hX, hi⟩ := h _ ((isSubrep_closure_sSup fun Y hY => (hS.prop.1 Y hY).1).orthogonal hρ) h0
  have ho : ∀ Y ∈ S, X ⟂ Y := fun Y hY =>
    hX.trans (Submodule.orthogonal_le ((le_sSup hY).trans (Submodule.le_topologicalClosure _)))
  have hXS : X ∈ S := hS.eq_of_subset (t := insert X S) ⟨by rintro Y (rfl | hY); exacts [hi, hS.prop.1 Y hY],
    hS.prop.2.insert fun Y hY _ => ⟨ho Y hY, (ho Y hY).symm⟩⟩ (Set.subset_insert _ _) ▸ Set.mem_insert _ _
  exact hi.2.1 (Submodule.isOrtho_self.1 (ho X hXS))
end GlobalTheory.DiscreteSum
