-- Prove2me | solution 1 for GlobalTheory.IntDiv.points_of_unifPre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:07:11.650318+00:00
-- url     : https://prove2.me/submissions/885349e4-283a-4517-8e45-700079b31013

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_54.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionApplyEqOfIsAlgClosed
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_bb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CardTorsionTranslateZerosLt
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_b6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RingHomFlatCodescendsAlongFaithfullyFlat
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfFlatFibresDvr
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_aa.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericFlatnessScheme
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralNthRootTestModelPoint
import Theorems.hex_65.hex_71.Thm_GlobalTheory_IntDiv_points_of_finite_surjective
import Theorems.hex_a1.hex_d8.Thm_GlobalTheory_FewZeros_exists_points_hom
import Theorems.hex_41.hex_86.Thm_GlobalTheory_FewZeros_finite_torsion_of_mulEquiv
import Theorems.hex_b0.hex_b8.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_e1.hex_79.Thm_GlobalTheory_ZJ_field_point_factor_dvr
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.IntDiv
namespace GlobalTheory.IntDiv
theorem _root_.solution (hm : MulNSt) {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {D : DegData V (IsLocalRing.maximalIdeal V)} {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
    {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G]
    (U : UnifPre (IsLocalRing.maximalIdeal V) D A G) {n : ℕ} (hn : 1 ≤ n) {K : Type} [Field K] [IsAlgClosed K]
    (t : Sp K ⟶ Sp V) :
    Finite {x : Over.mk t ⟶ G // x ^ n = 1} ∧ ∀ x : Over.mk t ⟶ G, ∃ y, y ^ n = x := by
  rcases ZJ.field_point_factor_dvr V K t with ⟨r, hr⟩ | ⟨r, hr⟩
  · have ht : Set.range t = {IsLocalRing.closedPoint V} := by
      have : ∀ z, t z = IsLocalRing.closedPoint V := fun z => by
        rw [hr, Scheme.Hom.comp_apply,
          Subsingleton.elim (α := PrimeSpectrum _) (r z) (IsLocalRing.closedPoint (IsLocalRing.ResidueField V))]
        exact IsLocalRing.comap_closedPoint (IsLocalRing.residue V)
      exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨IsLocalRing.closedPoint K, this _⟩, by rintro _ ⟨z, rfl⟩; exact this z⟩
    obtain ⟨p, h₁, h₂, h₃, -⟩ := FewZeros.exists_points_hom U t ht hn
    obtain ⟨m₁, -, m₂, -⟩ := hm _ D.toPre.P n hn
    obtain ⟨b₁, b₂⟩ := points_of_finite_surjective D.toPre.P.A n t
    refine ⟨h₃ b₁, fun x => ?_⟩
    obtain ⟨b, hb⟩ := b₂ (p x)
    obtain ⟨y, rfl⟩ := h₁ b
    obtain ⟨z, -, hz⟩ := h₂ (x * (y ^ n)⁻¹) (by rw [map_mul, map_inv, map_pow, hb, mul_inv_cancel])
    exact ⟨z * y, by rw [mul_pow, hz, inv_mul_cancel_right]⟩
  · obtain ⟨m₁, -, m₂, -⟩ := hm _ A n hn
    obtain ⟨b₁, b₂⟩ := points_of_finite_surjective A.A n r
    have := U.gen_hom
    let e₁ := TorsionLift.ptsEquiv (jK V) G (Over.mk r) t hr.symm
    let e₂ : (Over.mk r ⟶ (Over.pullback (jK V)).obj G) ≃* (Over.mk r ⟶ A.A) :=
      MulEquiv.ofBijective (IsMonHom.monoidHom U.gen.hom (Over.mk r))
        ⟨fun a b h => (cancel_mono U.gen.hom).1 h, fun b => ⟨b ≫ U.gen.inv, by
          change (b ≫ U.gen.inv) ≫ U.gen.hom = b
          simp⟩⟩
    let e := e₂.symm.trans e₁
    refine ⟨FewZeros.finite_torsion_of_mulEquiv e n b₁, fun x => ?_⟩
    obtain ⟨y, hy⟩ := b₂ (e.symm x)
    exact ⟨e y, by rw [← map_pow, hy, e.apply_symm_apply]⟩
end GlobalTheory.IntDiv
