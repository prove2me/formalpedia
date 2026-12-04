-- Prove2me | solution 1 for GlobalTheory.ConstModel.IsComp.isPullGtF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:17:20.478336+00:00
-- url     : https://prove2.me/submissions/7a4dab60-35e5-4041-bf74-56aed1e3b7f7

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_46.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullDegOfVal
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtTanRIffVanishes
import Theorems.hex_23.hex_4e.Thm_GlobalTheory_ConstModel_IsComp_om_eq
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_32.hex_90.Thm_P2M_GlobalTheory_ArcTransport_exists_good__b067f9275064
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
  Formalism.L2.Pj.QAt
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' R'' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [CommRing R''] [IsDomain R'']
  {f : R →+* R'} {f' : R' →+* R''} {D : DegPre R} {D' : DegPre R'} {D'' : DegPre R''}
open GlobalTheory.ConstModel.IsComp
variable {p : IsPullDeg f D D'} {q : IsPullDeg f' D' D''} {r : IsPullDeg (f'.comp f) D D''} (C : IsComp p q r)
include C
namespace GlobalTheory.ConstModel.IsComp
theorem _root_.solution {F : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]
    [Algebra (FractionRing R'') F] (hF : Compat (f'.comp f) F) (hF' : Compat f' F) {g : GtPtF D F} {g' : GtPtF D' F}
    {g'' : GtPtF D'' F} (H : IsPullGtF f p F g g') (H' : IsPullGtF f' q F g' g'') :
    IsPullGtF (f'.comp f) r F g g'' := by
  refine isPullGtF_of_val r hF ?_ fun χ y J J'' hJ hJ'' => ?_
  · rw [C.proj_eq, ← Category.assoc]
    exact (congrArg (· ≫ proj p) H'.1).trans H.1
  · obtain ⟨J', hJ'⟩ := DegPull.exists_good' D'.P.isLB (Z := Sp F) y
    have v := pullGt_val p H (q.xe χ) (𝟙 _) hJ hJ'
    have v' := pullGt_val q H' χ (𝟙 _) hJ' hJ''
    obtain ⟨hψ, -⟩ := H'.2 χ
    have a₀ : (cP D'' _ χ * g''.b).left ≫ proj q = 𝟙 _ ≫ (cP D' _ (q.xe χ) * g'.b).left := hψ 0
    have a₁ : (cP D'' (TF (R := R'') F) χ).left ≫ proj q = 𝟙 _ ≫ (cP D' (TF (R := R') F) (q.xe χ)).left := hψ 1
    have a₂ : g''.b.left ≫ proj q = 𝟙 _ ≫ g'.b.left := hψ 2
    have a₃ : (1 : TF (R := R'') F ⟶ D''.P.A).left ≫ proj q = 𝟙 _ ≫ (1 : TF (R := R') F ⟶ D'.P.A).left := hψ 3
    simp only [Category.id_comp] at v'
    rw [C.xe_eq, C.om_eq hJ hJ' hJ'', C.om_eq hJ hJ' hJ'', C.om_eq hJ hJ' hJ'', C.om_eq hJ hJ' hJ'', a₀, a₁, a₂, a₃]
    have alg : ∀ (U : Type) [CommGroup U] (a b c d a' b' c' d' v : U), a⁻¹ * b * c * d⁻¹ * (a'⁻¹ * b' * c' * d'⁻¹ * v) =
        (a * a')⁻¹ * (b * b') * (c * c') * (d * d')⁻¹ * v := fun U _ a b c d a' b' c' d' v => by
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel
    exact (v.trans (congrArg₂ (· * ·) rfl v')).trans (alg _ _ _ _ _ _ _ _ _ _)
end GlobalTheory.ConstModel.IsComp
