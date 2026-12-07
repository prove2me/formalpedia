-- Prove2me | solution 2 for GlobalTheory.Unfold.StdDual.lamStd_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:37:14.517009+00:00
-- url     : https://prove2.me/submissions/9d75b1e8-ef2b-4778-b622-a4d870b54840

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnimodularOfLocalStandardLatticeTranslates
import Theorems.hex_6f.hex_e0.Thm_GlobalTheory_Unfold_StdDual_int_span_right
import Theorems.hex_3c.hex_bb.Thm_GlobalTheory_Unfold_StdDual_int_span_left
import Theorems.hex_20.hex_59.Thm_GlobalTheory_Unfold_StdDual_h_prF_e
import Theorems.hex_0b.hex_14.Thm_GlobalTheory_Unfold_StdDual_h_prF_es
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_Unfold_StdDual_h_left_prF
import Theorems.hex_74.hex_ed.Thm_GlobalTheory_Unfold_StdDual_h_prF_right
import Theorems.hex_de.hex_e4.Thm_GlobalTheory_Unfold_StdDual_prF_mem_perp
import Theorems.hex_39.hex_f1.Thm_GlobalTheory_Unfold_StdDual_lamStd_eq
import Theorems.hex_f5.hex_1e.Thm_GlobalTheory_Unfold_StdDual_e_mem
import Theorems.hex_de.hex_a6.Thm_GlobalTheory_Unfold_StdDual_es_mem
import Theorems.hex_74.hex_5b.Thm_GlobalTheory_Unfold_StdDual_prF_gen
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_Unfold_StdDual_gen_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.StdDual
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
  (Fr : LocNG.FrameD H r)
namespace GlobalTheory.Unfold.StdDual
theorem _root_.solution (L : Submodule M.L.O (H.Wb Fr.f)) (hL : Fr.IsInner L) (x : V) :
    x ∈ Fr.LamStd L ↔ ∀ y ∈ Fr.LamStd L, H.h x y ∈ M.L.O := by
  rw [lamStd_eq]
  constructor
  · intro hx y hy
    refine int_span_left H _ y ?_ x hx
    intro x' hx'
    exact int_span_right H x' _ (fun y' hy' => gen_pair Fr L hL hx' hy') y hy
  · intro h
    apply Submodule.subset_span
    refine ⟨fun a => h _ (Submodule.subset_span (es_mem Fr L a)),
      fun a => h _ (Submodule.subset_span (e_mem Fr L a)), ⟨Fr.prF x, prF_mem_perp Fr x⟩, rfl, ?_⟩
    rw [hL.2.1]
    intro y hy
    have := h _ (Submodule.subset_span (prF_gen Fr L y hy))
    rwa [h_left_prF, h_prF_right Fr _ _ (h_prF_e Fr x) (h_prF_es Fr x)] at this
end GlobalTheory.Unfold.StdDual
