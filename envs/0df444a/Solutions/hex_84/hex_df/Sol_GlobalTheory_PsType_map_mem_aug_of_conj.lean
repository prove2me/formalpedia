-- Prove2me | solution 1 for GlobalTheory.PsType.map_mem_aug_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:16.036005+00:00
-- url     : https://prove2.me/submissions/d56909be-bad1-4880-9268-7cd8ff3a4d89

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_af.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterEigenspaceIsComplPrincipalSeriesTwistedStatement
import Definitions.hex_9c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigEqZeroOfMemAugOfNotIntertwineStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigTranslateOfSubMemAugStatement
import Definitions.hex_ca.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
open GlobalTheory GlobalTheory.PsType
namespace GlobalTheory.PsType
theorem _root_.solution {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
    (A B : Set G) (z : G) (h : ∀ y ∈ B, z * y * z⁻¹ ∈ A) (u : V) (hu : u ∈ aug π B (fun _ => 1)) :
    π z u ∈ aug π A (fun _ => 1) := by
  have hle : aug π B (fun _ => 1) ≤ (aug π A (fun _ => 1)).comap (π z) := by
    unfold aug
    refine Submodule.span_le.2 ?_
    rintro x ⟨y, hy, w, rfl⟩
    refine Submodule.subset_span ⟨z * y * z⁻¹, h y hy, π z w, ?_⟩
    have e : π (z * y * z⁻¹) (π z w) = π z (π y w) := by
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
      simp
    rw [e, map_sub, map_smul]
  exact hle hu
end GlobalTheory.PsType
