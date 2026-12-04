-- Prove2me | solution 1 for GlobalTheory.Ex.FamVal.fn_ext_pts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:00:26.095722+00:00
-- url     : https://prove2.me/submissions/1ae1bcfd-11db-4a79-8ca7-16dd505411f7

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.FamVal
open ReciprocityTheory.ChartRestriction.G.DVR
variable {F : Type} [Field F] {X Y : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
namespace GlobalTheory.Ex.FamVal
theorem _root_.solution [IsAlgClosed F] [IsReduced Y] (π : Y ⟶ Sp F) [LocallyOfFiniteType π] (z : Sp F) (U : Y.Opens)
    (a b : Γ(Y, U)) (h : ∀ x : Sp F ⟶ Y, x ≫ π = 𝟙 _ → x z ∈ U → gs x z U a = gs x z U b) : a = b := by
  have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace π
  rw [← sub_eq_zero]
  refine (basicOpen_eq_bot_iff _).1 ?_
  by_contra hne
  have hne' : ((Y.basicOpen (a - b) : Y.Opens) : Set Y).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun e => hne (SetLike.coe_injective e)
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints hne' (Y.basicOpen (a - b)).isOpen.isLocallyClosed
  let x : Sp F ⟶ Y := pointOfClosedPoint π y hc
  have hb : x z ∈ Y.basicOpen (a - b) := by
    rw [pointOfClosedPoint_apply π y hc z]
    exact hy
  have hU : x z ∈ U := Y.basicOpen_le _ hb
  have e := h x (pointOfClosedPoint_comp π y hc) hU
  rw [gs_eq x z _ hU, gs_eq x z _ hU, ← sub_eq_zero, ← map_sub, ← map_sub] at e
  have hb' : z ∈ (Sp F).basicOpen ((x.app U).hom (a - b)) := by
    rw [← Scheme.preimage_basicOpen]
    exact hb
  exact (((Sp F).mem_basicOpen _ z hU).1 hb').ne_zero e
end GlobalTheory.Ex.FamVal
