-- Prove2me | solution 1 for GlobalTheory.Unfold.StdDual.prF_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:04:44.522676+00:00
-- url     : https://prove2.me/submissions/3925ff0a-a8b4-4e6a-a94d-66a06acf57d1

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnimodularOfLocalStandardLatticeTranslates
import Theorems.hex_20.hex_59.Thm_GlobalTheory_Unfold_StdDual_h_prF_e
import Theorems.hex_0b.hex_14.Thm_GlobalTheory_Unfold_StdDual_h_prF_es
import Theorems.hex_de.hex_e4.Thm_GlobalTheory_Unfold_StdDual_prF_mem_perp
import Theorems.hex_d8.hex_66.Thm_GlobalTheory_Unfold_StdDual_prF_prF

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
theorem solution (L : Submodule M.L.O (H.Wb Fr.f)) (y : ↥(H.perp (H.X Fr.f))) (hy : H.mkW Fr.f y ∈ L) :
    Fr.prF y ∈ gen Fr L := by
  have hy0 : ∀ a, H.h y (Fr.e a) = 0 := fun a => y.2 _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨fun a => ?_, fun a => ?_, ⟨Fr.prF y, prF_mem_perp Fr y⟩, (prF_prF Fr y).symm, ?_⟩
  · rw [h_prF_es]; exact M.L.O.zero_mem
  · rw [h_prF_e]; exact M.L.O.zero_mem
  · have hd : Fr.prF (y : V) - y = -(∑ a, H.h y (Fr.es a) • Fr.e a) := by
      unfold FrameD.prF
      simp [hy0]
    have heq : H.mkW Fr.f ⟨Fr.prF y, prF_mem_perp Fr y⟩ = H.mkW Fr.f y := by
      unfold HermSp.mkW
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show Fr.prF (y : V) - y ∈ H.X Fr.f
      rw [hd]
      exact neg_mem (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
    rw [heq]; exact hy
