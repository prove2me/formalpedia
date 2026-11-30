-- Prove2me | solution 1 for GlobalTheory.PowerExamples.comm_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:15:13.036883+00:00
-- url     : https://prove2.me/submissions/caf3eebe-0e8c-4bd0-810d-02671d57588b

import Mathlib
import Definitions.hex_36.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LcgLinCombEqProd
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_69.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PullGenBoxGen
import Definitions.hex_6c.hex_4f.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_IsIsoPullbackHom
import Definitions.hex_9f.hex_19.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_BoxCubicalUnconditional
import Theorems.hex_a7.hex_54.Thm_GlobalTheory_PowerExamples_hom_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowerExamples
variable {S : Scheme.{0}}
namespace GlobalTheory.PowerExamples
theorem _root_.solution {G' G : Over S} [GrpObj G'] [GrpObj G] [IsCommMonObj G] {j : ℕ}
    (p : IsPowGrp G' G j) : IsCommMonObj G' where
  mul_comm := hom_ext p fun i => by
    have := p.hom i
    rw [Category.assoc, IsMonHom.mul_hom, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm]
end GlobalTheory.PowerExamples
