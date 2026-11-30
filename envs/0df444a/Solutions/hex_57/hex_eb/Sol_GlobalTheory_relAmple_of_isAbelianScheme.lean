-- Prove2me | solution 1 for GlobalTheory.relAmple_of_isAbelianScheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:09:52.084933+00:00
-- url     : https://prove2.me/submissions/c94d0491-e2af-4b7a-8cf5-5a4607305815

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_relAmple_of_isAmpleLB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
theorem _root_.solution (A : Over S) [GrpObj A] (hA : IsAbelianScheme A) {L : LB A.left} (hL : L.IsLB)
    (h : ∀ U : S.Opens, IsAffineOpen U → IsAmpleLB (L.pull (A.hom ⁻¹ᵁ U).ι)) : RelAmple A L :=
  have := hA.proper
  relAmple_of_isAmpleLB A hL h
end GlobalTheory
