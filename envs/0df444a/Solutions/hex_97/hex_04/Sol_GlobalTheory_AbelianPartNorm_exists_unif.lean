-- Prove2me | solution 1 for GlobalTheory.AbelianPartNorm.exists_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:31.242456+00:00
-- url     : https://prove2.me/submissions/47c9d219-0da9-4f14-b523-23ed673676c8

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_49.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2OfAnalyticGenerator
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_19.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormsEqOfKeyDataIsoComplex
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AbelianPartSectionNormSqEqThetaData
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_c6.hex_92.Thm_GlobalTheory_KeyCancel_appLE_eq_iff_stalk
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_KeyIsoNormal_exists_push
import Theorems.hex_31.hex_28.Thm_GlobalTheory_KeyIsoNormal_gm_eq_toStalk
import Theorems.hex_b4.hex_81.Thm_GlobalTheory_KeyIsoNormal_gs_eq_toStalk
import Theorems.hex_b0.hex_bc.Thm_GlobalTheory_KeyIsoNormal_gw_eq_toStalk
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_df.hex_85.Thm_GlobalTheory_PullHermitian_exists_chart
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix Topology
open MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open GlobalTheory GlobalTheory.AbelianPartNorm
open GlobalTheory.KeyIsoNormal
namespace GlobalTheory.AbelianPartNorm
theorem _root_.solution {P : Out.PolAV (Sp ℂ)} {rig : LB.Gen (P.L.pull (eSec P.A))} {th : P.L.Sec} {v : ℝ}
    (hv : Arch.IsThNormAt P rig th (RingHom.id ℂ) v) :
    ∃ (n : ℕ) (u : HolUnif P.A P.L n) (Hm : Matrix (Fin n) (Fin n) ℂ) (χ : u.Λ → ℂ)
      (θ : (Fin n → ℂ) → ℂ) (Fd : Set (Fin n → ℂ)),
      u.IsAH Hm χ ∧ u.IsRig rig ∧ u.IsFn th θ ∧ IsAddFundamentalDomain u.Λ Fd volume ∧
      v = (∫ z in Fd, ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (z ⬝ᵥ Hm.mulVec (star z)).re)) / (volume Fd).toReal := by
  obtain ⟨P', rig', th', φ, he, w, hc, hw, hr, hs, u', Hm, χ, θ, Fd, hAH, h₄, h₅, hFd, hv⟩ := hv
  have hid : spMap (RingHom.id ℂ) = 𝟙 (Sp ℂ) := Spec.map_id _
  have r := (maps_iff w _ (fun _ => eSec P.A) _ rig' rig (spMap (RingHom.id ℂ)) _
    (rigPull_le φ (spMap (RingHom.id ℂ)) he P.L) (fun _ => rfl)).1 hr
  rw [hid] at r he
  rw [Category.id_comp] at he
  have hc' := hc.congr hid rfl
  obtain ⟨u, hex, hΛ, hfr⟩ := exists_push P.isLB P'.isLB (Over.homMk φ (hc'.1.w.trans (Category.comp_id _))) hc' w
    ((isGen_iff w).1 hw) u'
  replace hex : ∀ z, (u.ex z).left = (u'.ex z).left ≫ φ := hex
  replace hfr : ∀ j k z, φ ((u'.ex z).left pt) ∈ P.L.U j → (u'.ex z).left pt ∈ P'.L.U k →
    u.fr j z = wv w (u'.ex z).left j k * u'.fr k z := hfr
  refine ⟨P'.g, u, Hm, fun l => χ ⟨l.1, hΛ ▸ l.2⟩, θ, Fd, ⟨hAH.1, hAH.2.1, fun l => hAH.2.2.1 _, fun l j z hz => ?_⟩,
    fun j hj => ?_, fun j z hz => ?_, hΛ ▸ hFd, hv⟩
  · rw [hex] at hz
    have hj : φ ((u'.ex z).left pt) ∈ P.L.U j := (top_le_preimage_iff_mem _ _).1 hz
    obtain ⟨k, hk⟩ := exists_chart P'.isLB ((u'.ex z).left pt)
    have hl : l.1 ∈ u'.Λ := hΛ ▸ l.2
    have hper : u'.ex (z + l) = u'.ex z := by rw [u'.ex_add, (u'.ker l).2 hl, _root_.mul_one]
    rw [hfr j k z hj hk, hfr j k (z + l) (hper ▸ hj) (hper ▸ hk), hper,
      hAH.2.2.2 ⟨l.1, hl⟩ k z ((top_le_preimage_iff_mem _ _).2 hk)]
    ring
  · have h0 : (u'.ex 0).left = eSec P'.A := by
      rw [(u'.ker 0).2 u'.Λ.zero_mem]
      change (toUnit _ ≫ η[P'.A]).left = η[P'.A].left
      rw [toUnit_unit, Category.id_comp]
    obtain ⟨k, hk⟩ := exists_chart P'.isLB (eSec P'.A pt)
    have hj' : φ (eSec P'.A pt) ∈ P.L.U (j PUnit.unit) := by
      have := mem_pull.1 (hj (Set.mem_univ pt))
      rw [← he] at this
      exact this
    have hk' : (𝟙 (Sp ℂ) : Sp ℂ ⟶ Sp ℂ) pt ∈ (P'.L.pull (eSec P'.A)).U (fun _ => k) := mem_pull.2 hk
    have e := congrArg Units.val (r _ (𝟙 (Sp ℂ)) pt j (fun _ => k) (fun _ => hj') (fun _ => hk))
    rw [Fintype.prod_unique, zpow_one, Category.id_comp, Category.id_comp, Units.val_mul] at e
    rw [hfr _ k 0 (h0 ▸ hj') (h0 ▸ hk), h0, h₄ (fun _ => k) ((top_le_preimage_iff_mem (𝟙 _) _).2 hk')]
    apply toStalk.injective
    rw [map_mul]
    exact (congrArg₂ (· * ·) (gw_eq_toStalk w _ hj' hk).symm (gm_eq_toStalk _ _ hk' _).symm).trans
      (e.symm.trans (gm_eq_toStalk _ _ (hj (Set.mem_univ pt)) _))
  · rw [hex] at hz ⊢
    have hj : φ ((u'.ex z).left pt) ∈ P.L.U j := (top_le_preimage_iff_mem _ _).1 hz
    obtain ⟨k, hk⟩ := exists_chart P'.isLB ((u'.ex z).left pt)
    have e := (KeyCancel.appLE_eq_iff_stalk w th th').1 hs _ (u'.ex z).left pt j k hj hk
    rw [gs_eq_toStalk _ _ hj, gs_eq_toStalk _ _ hk, gw_eq_toStalk w _ hj hk, ← map_mul] at e
    rw [toStalk.injective e, hfr j k z hj hk, h₅ k z ((top_le_preimage_iff_mem _ _).2 hk)]
    ring
end GlobalTheory.AbelianPartNorm
