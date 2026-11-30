-- Prove2me | solution 1 for GlobalTheory.EndCalc.add_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:09:43.140044+00:00
-- url     : https://prove2.me/submissions/b4836f7d-868b-42f4-9227-9aba4baa4056

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_8f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformizationEndomorphismOfLinear
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_9e.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_WeightedChartPullback_CancelSecAct
import Definitions.hex_d8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformizationEndomorphismCalculus
import Theorems.hex_34.hex_08.Thm_GlobalTheory_EndCalc_end_base_ext
import Theorems.hex_9e.hex_f7.Thm_GlobalTheory_EndCalc_end_char_ext
import Theorems.hex_3f.hex_d1.Thm_GlobalTheory_EndCalc_pullback_map_mul
import Theorems.hex_f7.hex_86.Thm_GlobalTheory_EndTorus_torusEndOf_iff_appTop
import Theorems.hex_6d.hex_b5.Thm_GlobalTheory_SplitTorusHom_appTop_mul_charUnit
import Theorems.hex_ad.hex_33.Thm_GlobalTheory_SplitTorusHom_charUnit_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.EndCalc
variable {R : Type} [CommRing R] [IsDomain R]
open GlobalTheory.TorusExt
variable {I : Ideal R} {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] {U : UnifPre I D A G}
namespace GlobalTheory.EndCalc
theorem _root_.solution (hR : AdmBase R I) (E E' E'' : EndU U) (h : E''.aG = E.aG * E'.aG) :
    E''.aB = E.aB * E'.aB ∧ E''.h = E.h + E'.h := by
  refine ⟨end_base_ext hR U fun e => ?_, AddMonoidHom.ext fun χ => ?_⟩
  · have := (U.gt e).q_hom
    rw [← E''.q_lin, h, pullback_map_mul, pullback_map_mul, MonObj.mul_comp, MonObj.comp_mul, E.q_lin, E'.q_lin]
  · obtain ⟨t, ht, e⟩ := E.i_lin 0
    obtain ⟨t', ht', e'⟩ := E'.i_lin 0
    obtain ⟨t'', ht'', e''⟩ := E''.i_lin 0
    have := (U.gt 0).i_hom
    refine end_char_ext hR U (h' := fun χ => E.h χ + E'.h χ) (t' := t * t') ht''
      ((EndTorus.torusEndOf_iff_appTop _ _).2 fun χ => ?_) ?_ χ
    · rw [SplitTorusHom.appTop_mul_charUnit, SplitTorusHom.charUnit_add,
        (EndTorus.torusEndOf_iff_appTop _ _).1 ht, (EndTorus.torusEndOf_iff_appTop _ _).1 ht']
    · rw [← e'', h, pullback_map_mul, MonObj.mul_comp, MonObj.comp_mul, e, e']
end GlobalTheory.EndCalc
