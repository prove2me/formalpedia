-- Prove2me | solution 1 for GlobalTheory.TermLat.exists_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:58:35.592494+00:00
-- url     : https://prove2.me/submissions/f1844a0b-ba68-45cb-b8fe-24d19a7bcc72

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Theorems.hex_f9.hex_32.Thm_GlobalTheory_TermLat_alg_mem
import Theorems.hex_d3.hex_49.Thm_GlobalTheory_TermLat_exists_one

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
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
theorem solution (L : LocE F E) (s : Finset E) :
    ∃ a : 𝒪[F], a ≠ 0 ∧ ∀ x ∈ s, algebraMap 𝒪[F] E a * x ∈ L.O := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert x s _ ih =>
    obtain ⟨a, ha, hs⟩ := ih
    obtain ⟨b, hb, hbx⟩ := exists_one L x
    refine ⟨a * b, mul_ne_zero ha hb, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [map_mul, mul_assoc]
      exact L.O.mul_mem (alg_mem L a) hbx
    · rw [map_mul, mul_right_comm]
      exact L.O.mul_mem (hs y hy) (alg_mem L b)
