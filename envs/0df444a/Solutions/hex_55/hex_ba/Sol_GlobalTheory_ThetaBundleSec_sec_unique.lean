-- Prove2me | solution 1 for GlobalTheory.ThetaBundleSec.sec_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T16:59:54.005774+00:00
-- url     : https://prove2.me/submissions/c71b61e1-c9af-4dfa-b65d-b0fe69c077f9

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_89.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfComplexPoints
import Definitions.hex_c4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowEqThetaLevelChar
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_existsUnique_point_of_ringHom
import Theorems.hex_2c.hex_8c.Thm_P2M_GlobalTheory_eq_of_valAt__eq_229a7b1c0d79
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ThetaBundleSec
open ThetaBundleSym
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.ThetaBundleSec
theorem _root_.solution [IsReduced A.left] [LocallyOfFiniteType A.hom] (u : HolUnif A L g) (n : ℕ)
    {θ : (Fin g → ℂ) → ℂ} {s s' : (lbPow L n).Sec} (hs : u.IsFnPow n s θ) (hs' : u.IsFnPow n s' θ) : s = s' := by
  have hf : s.f = s'.f := by
    funext j
    refine eq_of_valAt'_eq valAt'_rules existsUnique_point_of_ringHom A inferInstance inferInstance _ _ _
      fun x hx => ?_
    obtain ⟨z, rfl⟩ := u.ex_onto x
    rw [hs j z hx, hs' j z hx]
  cases s
  cases s'
  cases hf
  rfl
end GlobalTheory.ThetaBundleSec
