-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.lab_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:28:09.108053+00:00
-- url     : https://prove2.me/submissions/7965cab8-e99c-4dd2-bea8-e6e84cd6c09e

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Theorems.hex_61.hex_dc.Thm_GlobalTheory_ThetaCoord_lab_add
import Theorems.hex_d8.hex_81.Thm_GlobalTheory_ThetaCoord_lab_zero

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
variable {A : Over S} [GrpObj A] [IsCommMonObj A] {n M : ℕ} [NeZero M] {pt : Fin n → (T ⟶ A)}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution (h : ∀ i, pt i ^ M = 1) (k : ℕ) (a : Fin n → ZMod M) : lab pt (k • a) = lab pt a ^ k := by
  induction k with
  | zero => rw [zero_smul, lab_zero, pow_zero]
  | succ k ih => rw [succ_nsmul, lab_add h, ih, pow_succ]
end GlobalTheory.ThetaCoord
