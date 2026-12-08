-- Prove2me | solution 3 for GlobalTheory.UU.ExpTotal.gs_scal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:08:14.965065+00:00
-- url     : https://prove2.me/submissions/2365e8d0-93ba-47bf-9022-0a79bb376075

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePowerStatement
import Definitions.hex_2e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniquePullB
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_c0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFourierJacobiExpansionOverField
import Theorems.hex_c1.hex_4e.Thm_GlobalTheory_IndivisibleSection_gs_scal
import Theorems.hex_32.hex_2f.Thm_GlobalTheory_TwistLoc_gc_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ExpTotal
open GlobalTheory.TwistLoc (gc gc_mul)
variable {X X' W Y Z : Scheme.{0}}
theorem solution {R : Type} [CommRing R] (p : Y ⟶ Spec (CommRingCat.of R)) (r : Z ⟶ Y) (z : Z) (a : R) :
    gs r z ⊤ (scal p a) = gc (r ≫ p) z a := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scal; first | rfl | ring | abel | norm_num | simp_all | grind)
