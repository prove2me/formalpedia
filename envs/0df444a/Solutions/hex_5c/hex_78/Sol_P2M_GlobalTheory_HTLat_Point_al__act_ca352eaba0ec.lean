-- Prove2me | solution 1 for P2M_GlobalTheory_HTLat_Point_al__act_ca352eaba0ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T23:44:32.885688+00:00
-- url     : https://prove2.me/submissions/671f6376-8126-4049-b932-8f3f7eb055ff

import Mathlib
import Definitions.hex_c2.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StAvDefs
import Definitions.hex_4f.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LogAbsVpOfNormalised
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_ed.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniqueIsAl
import Definitions.hex_74.hex_56.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFiniteFlatTorsionOfIsGt
import Definitions.hex_01.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsGenericPointHom
import Definitions.hex_71.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteAndFlatTorsion
import Definitions.hex_f6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLim
import Definitions.hex_91.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionCharacterExtAndExistsOfIntegralPoints
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Theorems.hex_36.hex_5d.Thm_GlobalTheory_HTLat_Point_dlogTv_weilChar_act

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit GlobalTheory.KernelNoTorsion GlobalTheory.HodgeTateImage
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
attribute [instance] Point.grpG Point.commG Point.grpGt Point.commGt
open GlobalTheory.HTLat.Point
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O]
  [Algebra O C] {Λ : Type} [CommRing Λ] [StarRing Λ] (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
variable [IsAlgClosed C] [CharZero C]
variable [Algebra ℤ_[p] O]
namespace GlobalTheory.HTLat.Point
theorem _root_.solution (a : Λ) (t : P.T) : P.al₀ (P.actT a t) = omegaAct P.oGt a (P.al₀ t) := P.dlogTv_weilChar_act a t
end GlobalTheory.HTLat.Point
