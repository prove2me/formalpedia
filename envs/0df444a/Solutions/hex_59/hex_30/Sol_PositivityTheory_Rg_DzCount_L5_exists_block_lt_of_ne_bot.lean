-- Prove2me | solution 1 for PositivityTheory.Rg.DzCount.L5.exists_block_lt_of_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:22:49.860301+00:00
-- url     : https://prove2.me/submissions/b2768d0a-7eec-44fe-a375-61c00ec2fef5

import Mathlib
import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e9.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ExistsLiftUnipotentRadical
import Theorems.hex_bb.hex_9f.Thm_PositivityTheory_Rg_DzCount_L5_mem_unipotent_radical_iff_alt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
open PositivityTheory.Rg.DzCount.L5
variable {R : Type} [CommRing R] {s N : ℕ} {d : Fin s → ℕ} {e : (Σ a, Fin (d a)) ≃ Fin N}
namespace PositivityTheory.Rg.DzCount.L5
theorem _root_.solution (h : unipRad R e ≠ ⊥) : ∃ i j, blk e i < blk e j := by
  by_contra hc
  push Not at hc
  apply h
  rw [eq_bot_iff]
  intro u hu
  rw [Subgroup.mem_bot]
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_one]
  exact (mem_unipotent_radical_iff_alt.1 hu) i j (not_lt.2 (hc i j))
end PositivityTheory.Rg.DzCount.L5
