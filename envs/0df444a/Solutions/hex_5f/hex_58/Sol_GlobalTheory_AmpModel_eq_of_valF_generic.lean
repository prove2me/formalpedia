-- Prove2me | solution 1 for GlobalTheory.AmpModel.eq_of_valF_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:48:52.240857+00:00
-- url     : https://prove2.me/submissions/d43cc626-4764-4c52-b637-87384f901e05

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_84.hex_68.Thm_GlobalTheory_Points_valF_eq_valR
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
namespace GlobalTheory.AmpModel
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] (ξ : Sp K ⟶ X)
    (hξ : ∀ w, ξ w = genericPoint X) {U : X.Opens} (hU : ⊤ ≤ ξ ⁻¹ᵁ U) {a b : Γ(X, U)} (h : valF ξ U a = valF ξ U b) :
    a = b := by
  rw [← sub_eq_zero]
  by_contra h0
  have hne : ((X.basicOpen (a - b) : X.Opens) : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    exact fun e => h0 ((basicOpen_eq_bot_iff _).1 (SetLike.coe_injective e))
  have hu := (Points.le_preimage_basicOpen_iff ξ hU (a - b)).1 (top_le_preimage_of_specializes
    (fun w => by rw [hξ]; exact genericPoint_specializes _) hne.some_mem)
  refine hu.ne_zero ?_
  rw [Points.valF_eq_valR, Points.valF_eq_valR, Points.valR_eq ξ U hU, Points.valR_eq ξ U hU] at h
  rw [Points.valR_eq ξ U hU, map_sub, h, sub_self]
end GlobalTheory.AmpModel
