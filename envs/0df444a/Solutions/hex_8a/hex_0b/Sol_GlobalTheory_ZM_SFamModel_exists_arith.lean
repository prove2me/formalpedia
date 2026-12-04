-- Prove2me | solution 1 for GlobalTheory.ZM.SFamModel.exists_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:58:05.415097+00:00
-- url     : https://prove2.me/submissions/ab26e698-1155-4b49-9068-831047097d87

import Mathlib
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_NotPelRepOfTwoPoints
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_83.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsUnconditional
import Definitions.hex_20.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCyclotomicBaseRingInvertingPrime
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsIsE8IsSharpBasis
import Definitions.hex_3d.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsPelRepIsPEL
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_ae.hex_d9.Thm_GlobalTheory_UU_TorsionCount_card_torsion_points_unconditional
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_23.Thm_GlobalTheory_ZM_CycBase_exists_base
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ZM_SFam_sRep
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SFamModel
open Out.Inh GlobalTheory.ZM.Model GlobalTheory.ZM.DimZero
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {k : ℕ}
namespace GlobalTheory.ZM.SFamModel
theorem _root_.solution (n e p : ℕ) (hn : n.Prime) (hp : p.Prime) (hnp : n ≠ p) (he : 1 ≤ e) :
    (∃ (o : Type) (_ : CommRing o) (b : TBase o (n ^ e)) (em : o →+* ℂ) (F : SFam 0 (n ^ e) (b.ζ : o)),
      ArBase em ∧ Nonempty F.X) ∧ ∃ Ag : SiegelFamily 0 p (n ^ e), SRep Ag ∧ Nonempty Ag.X := by
  obtain ⟨o, _, b, em, j, hem, hj, -, hc⟩ := GlobalTheory.ZM.CycBase.exists_base n e p _ hn hp hnp he rfl
  have hk : 2 ≤ n ^ e := hn.two_le.trans (Nat.le_self_pow (by omega) n)
  have hζ : IsUnit (zetaZP p (n ^ e)) := hj ▸ b.ζ.isUnit.map j
  have hku : IsUnit ((n ^ e : ℕ) : ZP p (n ^ e)) := by
    have := b.unit.map j
    rwa [map_natCast] at this
  haveI := hem.1
  refine ⟨⟨o, _, b, em, zeroFamLevel b.ζ.isUnit b.unit hk, hem, (inferInstance : Nonempty (Sp o))⟩,
    _, (zeroFamLevel hζ hku hk).sRep (zeroFamLevel hζ hku hk).smooth (inferInstanceAs (QuasiCompact (𝟙 _)))
    (zeroFamLevel hζ hku hk).princ ?_ ?_, (inferInstance : Nonempty (Sp (ZP p (n ^ e))))⟩
  · intro C O _ _ _ _ _ _ _ _ hO _ β c _ _
    haveI : IsDomain O := hO.1.isDomain _
    haveI := isIso_of_count GlobalTheory.UU.TorsionCount.card_torsion_points_unconditional hζ hku hk c
    exact ⟨spMap β, Category.comp_id _, siegPB_zero c _ _ _⟩
  · intro K _ x _ _ _
    exact hc K x
end GlobalTheory.ZM.SFamModel
