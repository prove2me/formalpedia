-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.prod_splitSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:56:37.678141+00:00
-- url     : https://prove2.me/submissions/47c2086a-f696-448e-a13e-340611c68bbe

import Mathlib
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
import Definitions.hex_86.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviMulti
import Theorems.hex_db.hex_43.Thm_GroundTheory_Automorphic_GodementJacquet_RatFE_congr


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
universe uF u w
variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a : ι}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {M : Type*} [CommMonoid M] (f : ∀ i, GL (Fin (d i)) F → M)
    (g : GL (Fin (d a)) F) (y : ∀ i : {i // i ≠ a}, GL (Fin (d i)) F) :
    ∏ i, f i (splitSymm d a g y i) = f a g * ∏ j : {i // i ≠ a}, f j (y j) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a, splitSymm_apply_self]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [splitSymm_apply_ne]
end GroundTheory.Automorphic.GodementJacquet
