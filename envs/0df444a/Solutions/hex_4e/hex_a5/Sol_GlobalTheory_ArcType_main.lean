-- Prove2me | solution 1 for GlobalTheory.ArcType.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:59:46.832626+00:00
-- url     : https://prove2.me/submissions/a9ae2aad-0b41-4aca-a437-3a64b10467fa

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_eb.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangentStatement
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_2a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterAnalyticVectorsIndependentBlockType
import Theorems.hex_af.hex_be.Thm_GlobalTheory_ArcType_ext_of_injective
import Theorems.hex_dc.hex_f2.Thm_GlobalTheory_ArcType_act_eq
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_ArcType_coeff_eq
import Theorems.hex_59.hex_54.Thm_GlobalTheory_ArcType_left_eq_of_comb
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_93.hex_4d.Thm_GlobalTheory_ConstLie_eq_of_red
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_d0.hex_02.Thm_GlobalTheory_ExpTan_IsJet_unique
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_b2.hex_3b.Thm_GlobalTheory_LieCombBaseChange_dualMap_epsScale
import Theorems.hex_c2.hex_cc.Thm_GlobalTheory_LieCombBaseChange_epsScale_over
import Theorems.hex_23.hex_ce.Thm_GlobalTheory_Relab_relab_good
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_T_exists_unique_constant_tangent_vectors_along_arc
import Theorems.hex_d7.hex_7e.Thm_GlobalTheory_T_lieImg_iff_isLieComb_of_gtComb
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_T_torusExt_exponential_derivative_bijective_tangent
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.ArcType
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries MonObj
namespace GlobalTheory.ArcType
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (Ha : HolArc Y σ a χ W Uw.F) [Algebra c.F ℂ⸨X⸩] (y : FrPt Xo c ℂ⸨X⸩) (e : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Out.GtPt a.D₀ (epsR ℂ)) (th : a.D₀.P.L.Sec) (z : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Fin Uw.g → ℂ)), GoodEmb c σ → (∀ x : c.F, algebraMap c.F ℂ⸨X⸩ x = HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.C (R := ℂ) (σ x))) → Mono Y.j → IsArcFr W e th (HahnSeries.ofPowerSeries ℤ ℂ) y → (∀ τ i, AnVec Ha (e τ i) (z τ i)) → (∀ τ, LinearIndependent ℂ (z τ) ∧ ∀ i jj, z τ i jj ≠ 0 → (Uw.e jj).1 = τ) := by
  intro hL _ E _ _ _ H Dw l Xo c σ r U Uw _ _ O _ β Y a χ W Ha _ y e th z hσ halg _ hF hz τ
  have hG := hL.globalFns
  have ex := GlobalTheory.T.exists_unique_constant_tangent_vectors_along_arc hG E H Dw l Xo c O β Y ℂ _ a χ W
  have lin := GlobalTheory.T.lieImg_iff_isLieComb_of_gtComb hG E H Dw l Xo c O β Y ℂ _ a χ W
  obtain ⟨an₁, an₂, an₃, an₄⟩ := GlobalTheory.T.torusExt_exponential_derivative_bijective_tangent hG E H Dw l Xo c σ O β Y a χ W _ _ _ Ha
  obtain ⟨_, t', m1, m2, _, -, -, -, -, -, hu, -⟩ := hF
  choose v u' hv h₁ h₂ hover using hu τ
  have hi : Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ) := HahnSeries.ofPowerSeries_injective
  let u : Fin (Dw.mult τ) → (epsR ℂ⸨X⸩ ⟶ t'.G) := fun i => Over.homMk (u' i) (hover i)
  refine ⟨Fintype.linearIndependent_iff.2 fun cf hcf i => ?_, fun i jj hjj => ?_⟩
  · obtain ⟨o, ho, -⟩ := an₂ 0
    have c₀ := (an₄ 0 Fin.elim0 Fin.elim0 Fin.elim0 o (fun j => j.elim0)).2 (by simpa using ho)
    have h₀ := (lin 0 _ _ o Fin.elim0 1 (fun j => j.elim0) c₀).2 ⟨Fin.elim0, fun j => j.elim0, by simp⟩
    have c₁ := (lin _ cf _ o v 1 hv ((an₄ _ cf _ _ o (hz τ)).2 (hcf ▸ ho))).1 h₀
    have c₂ := (lin _ 0 _ o v 1 hv ((an₄ _ 0 _ _ o (hz τ)).2 (by simpa using ho))).1 h₀
    exact PowerSeries.C_injective (hi (coeff_eq y m1 m2.cart τ (u := u) h₁ h₂ c₁ c₂ i))
  · refine (GlobalTheory.Relab.relab_good E H l c σ hσ).1.1 ?_
    refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 E)) (RingHom.ext fun x => ?_)
    by_cases hx : x = 0
    · simp [hx]
    have ht := ((ex _).2 _ (hv i)).1 (an₃ _ _ (hz τ i))
    obtain ⟨ν₁, hν₁, -⟩ := an₂ (fun k => relab c σ (Uw.e k).1 (x : E) * z τ i k)
    obtain ⟨v₁, hv₁, -⟩ := (ex ν₁).1
    have e₁ := act_eq Ha hx (hz τ i) (hv i) ht hν₁ hv₁ (((ex _).2 _ hv₁).1 (an₃ _ _ hν₁))
    obtain ⟨ν₂, hν₂, -⟩ := an₂ (σ (embK c τ x) • z τ i)
    obtain ⟨v₂, hv₂, -⟩ := (ex ν₂).1
    have e₂ := left_eq_of_comb ((lin 1 (fun _ => σ (embK c τ x)) (fun _ => e τ i) ν₂ (fun _ => v i) v₂
      (fun _ => hv i) ((an₄ 1 _ _ (fun _ => z τ i) ν₂ fun _ => hz τ i).2 (by simpa using hν₂))).1 hv₂)
    have e₃ : v₁.left = v₂.left := by
      refine ext_of_injective hi (Eq.trans (((ex _).2 _ hv₁).1 (an₃ _ _ hν₁))
        (Eq.symm (((ex _).2 _ hv₂).1 (an₃ _ _ hν₂)))) ?_
      have e₄ : u' i ≫ (t'.act.act x).left = spMap (epsMul (algebraMap c.F ℂ⸨X⸩ (embK c τ x))) ≫ u' i := by
        refine m1.cart.1.hom_ext ?_ ?_
        · rw [Category.assoc, m1.act x, ← Category.assoc, h₁, Category.assoc, h₁]
          exact y.eig τ i x
        · rw [Category.assoc, Over.w, Category.assoc, hover]
          exact (LieCombBaseChange.epsScale_over _).symm
      have e₅ := congrArg (· ≫ m2.φ) e₄
      simp only [Category.assoc] at e₅
      rw [m2.act x, ← Category.assoc, h₂, halg] at e₅
      rw [e₁, e₂, Over.comp_left]
      refine (Category.assoc _ _ _).symm.trans (e₅.trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (v i).left)
        (LieCombBaseChange.dualMap_epsScale _ _).symm).trans (Category.assoc _ _ _))
    obtain rfl : ν₁ = ν₂ := ConstLie.eq_of_red W hG hv₁ hv₂ (congrArg _ e₃)
    exact mul_right_cancel₀ hjj (congrFun ((an₁ _ (an₃ _ _ hν₁)).unique hν₁ hν₂) jj)
end GlobalTheory.ArcType
