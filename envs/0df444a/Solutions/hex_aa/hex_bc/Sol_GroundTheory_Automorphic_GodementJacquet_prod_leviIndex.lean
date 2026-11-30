-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.prod_leviIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:01.129245+00:00
-- url     : https://prove2.me/submissions/e6b0fa5d-14c1-48f7-8689-604171d4dab7

import Mathlib
import Definitions.hex_86.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviMulti
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_cc.hex_d3.Def_GroundTheory_AutomorphicForms_GL2_GJFELevi
import Theorems.hex_ba.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_leviIdx_bijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure Parabolic
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {M : Type*} [CommMonoid M] (f : LeviIndex n β → M) :
    ∏ ij, f ij = ∏ a : Set.range β, ∏ p : Fin (blockSize β a) × Fin (blockSize β a),
      f (leviIdx β a p.1 p.2) := by
  rw [← Fintype.prod_equiv (Equiv.ofBijective _ leviIdx_bijective) (fun p => f (leviIdx β p.1 p.2.1 p.2.2)) f
    (fun p => rfl), Fintype.prod_sigma]
end GroundTheory.Automorphic.GodementJacquet
