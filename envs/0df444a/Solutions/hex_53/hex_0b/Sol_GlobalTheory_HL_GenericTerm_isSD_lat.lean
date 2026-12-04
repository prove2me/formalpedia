-- Prove2me | solution 1 for GlobalTheory.HL.GenericTerm.isSD_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:47:42.738061+00:00
-- url     : https://prove2.me/submissions/f8163f82-38a9-4f8f-88df-4689e6f360c0

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
import Definitions.hex_ea.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianMovePreservesFrameLatticeLevels
import Definitions.hex_7e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameMoveCharacterNeOne
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Definitions.hex_93.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsCorrespond
import Definitions.hex_48.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericLocalTermsSelfDualLattices
import Theorems.hex_5b.hex_6f.Thm_GlobalTheory_HL_CoordInnerSnd_mem_lat
import Theorems.hex_7f.hex_2c.Thm_GlobalTheory_HL_CoordTerm_mem_lat
import Theorems.hex_51.hex_ed.Thm_GlobalTheory_HL_StdLat_mem_lat
import Theorems.hex_bd.hex_5e.Thm_GlobalTheory_LocOver_TermLat_cj_mem
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_UnramOrder_cj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GenericTerm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r k : ℕ}
variable {P : LocNG.FPair H r} {S : Frames M.L r k}
namespace GlobalTheory.HL.GenericTerm
theorem _root_.solution (c : Coord P S) (Λ : Submodule M.L.O V) (h : H.IsSelfDual Λ) :
    IsSD M.L S.Hm (c.lat Λ) := by
  obtain ⟨hfg, hsp, hd⟩ := h
  have e : ∀ x y, hf M.L S.Hm (c.e y) (c.e x) = H.h y x := fun x y => c.h_eq y x
  refine ⟨⟨hfg.map _, ?_⟩, fun y => ?_⟩
  · have h1 : ((c.lat Λ : Submodule M.L.O S.V) : Set S.V) = (c.e : V →ₗ[E] S.V) '' (Λ : Set V) := by
      rw [Coord.lat, Submodule.map_coe]; rfl
    rw [h1, Submodule.span_image, hsp, Submodule.map_top]
    exact LinearEquiv.range c.e
  · obtain ⟨z, rfl⟩ := c.e.surjective y
    rw [CoordTerm.mem_lat, hd z]
    constructor
    · intro h w hw
      have h2 := h (c.e w) ((CoordTerm.mem_lat c Λ w).2 hw)
      rw [e] at h2
      rw [H.h_herm w z]
      exact GlobalTheory.LocOver.TermLat.cj_mem h2
    · intro h x hx
      obtain ⟨w, rfl⟩ := c.e.surjective x
      rw [e, H.h_herm z w]
      exact GlobalTheory.LocOver.TermLat.cj_mem (h w ((CoordTerm.mem_lat c Λ w).1 hx))
end GlobalTheory.HL.GenericTerm
