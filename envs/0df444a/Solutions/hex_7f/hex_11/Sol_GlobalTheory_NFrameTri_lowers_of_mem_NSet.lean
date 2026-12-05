-- Prove2me | solution 1 for GlobalTheory.NFrameTri.lowers_of_mem_NSet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:28.257219+00:00
-- url     : https://prove2.me/submissions/54b2e11a-0c1d-41ca-af70-cf3c98403d1e

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_ba.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFamilyUnitriangularChangeOfMemFrameUnipotent
import Theorems.hex_23.hex_c3.Thm_GlobalTheory_NFrameTri_Fj_le_flag
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_NFrameTri_last_mem_perp
import Theorems.hex_fd.hex_15.Thm_GlobalTheory_NFrameTri_lowers_of_gen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
open GlobalTheory GlobalTheory.NFrameTri
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
theorem solution {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) {n : V ≃ₗ[E] V} (hn : n ∈ Fr.NSet) :
    Lowers Fr.f n := by
  obtain ⟨-, h1, h2⟩ := hn
  apply lowers_of_gen
  intro b
  induction b using Fin.lastCases with
  | last =>
    refine Submodule.span_mono ?_ (h2 _ (last_mem_perp Fr))
    rintro _ ⟨a, rfl⟩
    exact ⟨a.castSucc, a.isLt, rfl⟩
  | cast a =>
    exact Fj_le_flag Fr _ (h1 (a.val + 1) a.isLt (Fr.e a)
      (Submodule.subset_span ⟨a, Nat.lt_succ_self _, rfl⟩))
