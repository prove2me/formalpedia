-- Prove2me | solution 1 for GlobalTheory.DegMove.isUnimod_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:46:55.322216+00:00
-- url     : https://prove2.me/submissions/49691adf-80d1-4621-b6b9-a9e6c34f493e

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_DegMove_ext_smul
import Theorems.hex_ba.hex_19.Thm_GlobalTheory_DegMove_span_smul
import Theorems.hex_80.hex_18.Thm_GlobalTheory_DegMove_dual_smul
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegMove
variable {R K V : Type} [CommRing R] [Field K] [StarRing K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {H : HermSpace K V} {r : ℕ} {s : V ≃ₗ[K] V}
namespace GlobalTheory.DegMove
theorem _root_.solution (hs : s ∈ isomGrp H) (A : Submodule R V) : IsUnimod H (s • A) ↔ IsUnimod H A := by
  have key : ∀ (t : V ≃ₗ[K] V) (B : Submodule R V), t ∈ isomGrp H → IsUnimod H B → IsUnimod H (t • B) := by
    rintro t B ht ⟨⟨⟨N, hN, hB⟩, hsp⟩, hd⟩
    refine ⟨⟨⟨t • N, hN.map _, ?_⟩, ?_⟩, by rw [dual_smul ht, hd]⟩
    · rw [hB]; simp
    · rw [span_smul, hsp]
      exact (ext_smul t fun x => by simp).symm
  refine ⟨fun h => ?_, key s A hs⟩
  simpa using key s⁻¹ _ ((isomGrp H).inv_mem hs) h
end GlobalTheory.DegMove
