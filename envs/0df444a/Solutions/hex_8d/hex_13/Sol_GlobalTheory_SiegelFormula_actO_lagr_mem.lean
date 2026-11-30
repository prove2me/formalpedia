-- Prove2me | solution 1 for GlobalTheory.SiegelFormula.actO_lagr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:17:12.983478+00:00
-- url     : https://prove2.me/submissions/e59cf0fb-cf82-48ca-a97d-e4530e6b343b

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Theorems.hex_06.hex_1d.Thm_GlobalTheory_SiegelFormula_mem_range_lagr
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula
variable {D : D7}
namespace GlobalTheory.SiegelFormula
theorem _root_.solution (A B : HSp D) {p : GA D (dblSp A)} (hp : p ∈ siegel A) (h : GA D B) (y : Mx D B.rank A.rank) :
    actO (dblSp A) B p h (lagr A B y) ∈ Set.range (lagr A B) := by
  refine (mem_range_lagr A B _).2 fun v => ?_
  have h1 := (mem_siegelOf.1 (inv_mem hp)).mulVec_diag v
  have h2 := (mem_range_lagr A B _).1 ⟨y, rfl⟩
  unfold actO
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  erw [h1, h2, Matrix.mulVec_zero]
end GlobalTheory.SiegelFormula
