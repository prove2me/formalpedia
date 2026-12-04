-- Prove2me | solution 1 for GroundTheory.ProfCoh.infCompletionUnitsRep_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:40:24.901067+00:00
-- url     : https://prove2.me/submissions/bc89ec96-e657-4d6b-9fbe-a8311a99cf5b

import Mathlib
import Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_43.hex_74.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_LocalTransition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField IsDedekindDomain GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange FiniteSubfield IdeleLimit SemiLocal
open scoped Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
variable {v : InfinitePlace K.1} (w : v.placesOver F.1) (w' : v.placesOver E.1) [hw : w'.1.LiesOver w.1]
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : Additive (w.1.Completion)ˣ) :
    ((Additive.toMul (α := (w'.1.Completion)ˣ) ((infCompletionUnitsRep (w := w) (w' := w')).hom a) :
      (w'.1.Completion)ˣ) : w'.1.Completion) =
      NumberField.LiesOver.completionMap (v := w.1) (w := w'.1)
        (Additive.toMul (α := (w.1.Completion)ˣ) a : w.1.Completion) :=
  rfl
end GroundTheory.ProfCoh
