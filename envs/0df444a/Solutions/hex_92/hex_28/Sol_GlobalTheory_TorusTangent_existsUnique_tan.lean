-- Prove2me | solution 1 for GlobalTheory.TorusTangent.existsUnique_tan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:54:25.045646+00:00
-- url     : https://prove2.me/submissions/b7f9b7fb-3dc9-4774-8e63-7c7678a2d6cb

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsLocalRingDual
import Theorems.hex_f9.hex_3e.Thm_GlobalTheory_TorusTangent_valR_id_top
import Theorems.hex_ed.hex_d5.Thm_GlobalTheory_TorusTangent_fst_inl
import Theorems.hex_51.hex_9c.Thm_GlobalTheory_TorusTangent_exists_hasVal
import Theorems.hex_3e.hex_76.Thm_GlobalTheory_TorusTangent_exists_pt
import Theorems.hex_41.hex_66.Thm_GlobalTheory_TorusTangent_ext_of_hasVal
import Theorems.hex_d5.hex_25.Thm_GlobalTheory_TorusTangent_zeroT_left
import Theorems.hex_f3.hex_28.Thm_GlobalTheory_TorusTangent_dlog_iff_hasVal
import Theorems.hex_aa.hex_98.Thm_GlobalTheory_TorusTangent_hasVal_spMap
import Theorems.hex_9b.hex_be.Thm_GlobalTheory_TorusTangent_fst_of_tan
import Theorems.hex_4d.hex_e8.Thm_GlobalTheory_TorusTangent_oneAdd_add
import Theorems.hex_56.hex_cb.Thm_GlobalTheory_TorusTangent_valR_oneAdd
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2f.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_pt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusTangent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
variable {A : Type} [CommRing A] [IsDomain A] {D : Out.DegPre A}
variable [IsLocalRing (DualNumber A)]
namespace GlobalTheory.TorusTangent
theorem _root_.solution [IsLocalRing A] (φ : D.X →+ A) : ∃! ν : Out.GtPt D (epsR A),
    GtTanR ν ∧ ν.b = Out.DegPre.zeroT D (epsR A) ∧ ∀ x, Dlog ν x (φ x) := by
  obtain ⟨ν, hb, hv⟩ := exists_pt (D := D) (T := epsR A) (fun x => oneAdd (φ x)) fun x y => by
    rw [map_add, oneAdd_add]
  refine ⟨ν, ⟨?_, hb, fun x => (dlog_iff_hasVal ν hb x (hv x) _).2 (by rw [valR_oneAdd]; simp)⟩, ?_⟩
  · obtain ⟨g₀, h₀, v₀⟩ := exists_pt (D := D) (T := Over.mk (𝟙 (Sp A))) (fun _ => 1) fun _ _ => (_root_.mul_one _).symm
    refine ⟨g₀, ⟨h₀, fun x => corr_of_val D.P.isLB fun y J hJ => ?_⟩, ?_, fun x => corr_of_val D.P.isLB fun y J hJ => ?_⟩
    · rw [v₀ x _ _ y J hJ, map_one, val_one]
    · rw [h₀, hb, zeroT_left, zeroT_left, ← Category.assoc]
      exact congrArg (· ≫ eSec D.P.A) fst_inl.symm
    · refine (v₀ x _ _ y J hJ).trans (Units.ext (Eq.trans ?_
        (hasVal_spMap (hv x) (TrivSqZeroExt.fstHom A A A).toRingHom hJ).symm))
      rw [valR_oneAdd, map_one]
      simp
  · rintro ν' ⟨ht, hb', hd⟩
    refine ext_of_hasVal (hb'.trans hb.symm) _ (fun x => ?_) hv
    obtain ⟨c, hc⟩ := exists_hasVal ν' hb' x
    have h₁ := fst_of_tan ht hc
    have h₂ := (dlog_iff_hasVal ν' hb' x hc _).1 (hd x)
    have : c = oneAdd (φ x) := by
      apply Units.ext
      apply (Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))).commRingCatIsoToRingEquiv.injective
      refine (valR_id_top _).symm.trans (Eq.trans ?_ (valR_id_top _))
      rw [valR_oneAdd]
      rw [h₁] at h₂
      ext
      · rw [h₁]; simp
      · rw [h₂]; simp
    exact this ▸ hc
end GlobalTheory.TorusTangent
