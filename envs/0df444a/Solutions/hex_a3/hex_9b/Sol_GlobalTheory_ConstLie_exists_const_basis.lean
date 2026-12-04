-- Prove2me | solution 1 for GlobalTheory.ConstLie.exists_const_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:38:59.346975+00:00
-- url     : https://prove2.me/submissions/29af5d56-55cb-4639-8dd1-a1e9f76d766b

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_be.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LieEig
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Theorems.hex_c7.hex_09.Thm_GlobalTheory_ConstLie_exists_gtComb
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_ConstLie_red_eq_of_comb
import Theorems.hex_ba.hex_e0.Thm_GlobalTheory_ConstLie_isTangent_iff_comb
import Theorems.hex_12.hex_63.Thm_GlobalTheory_ConstLie_isLieBasis_of_red
import Theorems.hex_93.hex_4d.Thm_GlobalTheory_ConstLie_eq_of_red
import Theorems.hex_7d.hex_8c.Thm_GlobalTheory_ConstLie_exists_red
import Theorems.hex_8b.hex_15.Thm_GlobalTheory_ConstLie_exists_act
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_T_exists_unique_constant_tangent_vectors_along_arc
import Theorems.hex_d7.hex_7e.Thm_GlobalTheory_T_lieImg_iff_isLieComb_of_gtComb
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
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
open GlobalTheory GlobalTheory.ConstLie
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped MonObj
namespace GlobalTheory.ConstLie
theorem _root_.solution : Out.GlobalFnsSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A] (b : O →+* A) (a : ArcIn Dw l β A b) (χ : Sp (PowerSeries A) ⟶ Y.X) (W : Wit Y a χ), ∃ (g : ℕ) (e : Fin g → Out.GtPt a.D₀ (epsR A)) (v : Fin g → (epsR (PowerSeries A) ⟶ W.t.G)) (M : 𝓞 E → Matrix (Fin g) (Fin g) A), (∀ i, GtTanR (e i) ∧ LieImg W (e i) (v i)) ∧ IsLieBasis v ∧ (∀ ν, GtTanR ν → ∃! cf : Fin g → A, GtComb cf e ν) ∧ ∀ (x : 𝓞 E) i, IsLieComb (fun k => PowerSeries.C (R := A) (M x i k)) v (v i ≫ W.t.act.act x) := by
  intro hG E _ _ _ H Dw l Xo c O _ β Y A _ _ _ _ b a χ W
  have ex := GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hG E H Dw l Xo c O β Y A b a χ W
  have lin := GlobalTheory.T.lieImg_iff_isLieComb_of_gtComb hG E H Dw l Xo c O β Y A b a χ W
  have := W.P.U.smooth
  obtain ⟨n, w, hw⟩ := Chart.exists_isLieBasis W.t.G this
  choose e v hv hr using fun i => exists_red W hG (w i)
  have hb : IsLieBasis v := by
    have : IsLocalHom (PowerSeries.constantCoeff (R := A)) := ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.2 h⟩
    refine isLieBasis_of_red (PowerSeries.constantCoeff (R := A)) hw (fun i => ?_) hr
    obtain ⟨o, ho⟩ := exists_gtComb (D := a.D₀) (m := 0) Fin.elim0 Fin.elim0
    obtain ⟨ν, hν⟩ := exists_gtComb (fun _ : Fin 1 => 0) (fun _ => e i)
    obtain ⟨t, ht, -⟩ := (ex ν).1
    have h₀ := (lin 0 _ _ o Fin.elim0 1 (fun j => j.elim0) ho).2 ⟨Fin.elim0, fun j => j.elim0, by simp⟩
    have h₁ := (lin 1 _ _ ν (fun _ => v i) t (fun _ => hv i) hν).1 ht
    obtain rfl : ν = o := eq_of_red W hG ht h₀
      (red_eq_of_comb _ h₁ ((isTangent_iff_comb _).1 (hw.1 i)) (fun _ => by simp) fun _ => hr i)
    obtain rfl : t = 1 := (ex ν).1.unique ht h₀
    exact (isTangent_iff_comb _).2 (by simpa only [map_zero] using h₁)
  have hu : ∀ ν, GtTanR ν → ∃! cf : Fin n → A, GtComb cf e ν := fun ν hν => by
    obtain ⟨t, ht, -⟩ := (ex ν).1
    obtain ⟨cf, hc, hu⟩ := hb.2 t (((ex ν).2 t ht).1 hν)
    obtain ⟨ν', hν'⟩ := exists_gtComb (fun i => PowerSeries.constantCoeff (cf i)) e
    obtain ⟨t', ht', -⟩ := (ex ν').1
    obtain rfl : ν = ν' := eq_of_red W hG ht ht'
      (red_eq_of_comb _ hc ((lin n _ e ν' v t' hv hν').1 ht') (fun i => by simp) fun _ => rfl)
    refine ⟨_, hν', fun cf' h' => funext fun i => ?_⟩
    rw [← hu _ ((lin n _ e ν v t hv h').1 ht)]
    simp
  have hM : ∀ (x : 𝓞 E) i, ∃ m : Fin n → A,
      IsLieComb (fun k => PowerSeries.C (R := A) (m k)) v (v i ≫ W.t.act.act x) := fun x i => by
    obtain ⟨ν', hν'⟩ := exists_act W hG (hv i) x
    have := W.t.act.hom x
    have ht : IsTangent (v i ≫ W.t.act.act x) :=
      (Chart.isTan_iff _).1 (Chart.isTan_comp ((Chart.isTan_iff _).2 (hb.1 i)) _)
    obtain ⟨m, hm, -⟩ := hu ν' (((ex ν').2 _ hν').2 ht)
    exact ⟨m, (lin n m e ν' v _ hv hm).1 hν'⟩
  choose M hM using hM
  exact ⟨n, e, v, fun x => Matrix.of (M x), fun i => ⟨((ex _).2 _ (hv i)).2 (hb.1 i), hv i⟩, hb, hu, hM⟩
end GlobalTheory.ConstLie
