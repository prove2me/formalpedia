-- Prove2me | solution 1 for GlobalTheory.ArcQ.anVec_torusLetter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:07.521133+00:00
-- url     : https://prove2.me/submissions/7589796d-a000-4ff6-9aa7-2fc23e801b86

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_69.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_TBIdemDen
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_67.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AnVecTorusLetter
import Theorems.hex_39.hex_c8.Thm_GlobalTheory_ArcQ_TorusLetter_valR_eq_mul
import Theorems.hex_94.hex_0f.Thm_P2M_GlobalTheory_ArcQ_TorusLetter_gt_T_eq_270c4dbae87c
import Theorems.hex_f7.hex_0a.Thm_GlobalTheory_ArcQ_TorusLetter_zeroT_left
import Theorems.hex_45.hex_72.Thm_GlobalTheory_ArcQ_TorusLetter_tf_hom
import Theorems.hex_d0.hex_2c.Thm_GlobalTheory_ArcQ_TorusLetter_fderiv_of_exp
import Theorems.hex_f6.hex_75.Thm_GlobalTheory_ArcQ_TorusLetter_sum_dual_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_ArcQ_holArc_nilpotent
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d0.hex_07.Thm_GlobalTheory_TorusExt_isTorusPtF_iff_isTorusPt
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_ZH_CrdCalc_valR_spMap
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open scoped Classical
open GlobalTheory GlobalTheory.ArcQ
open TorusLetter MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.ArcQ
theorem _root_.solution : Out.GlobalFnsSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) (ξ : Module.Dual ℤ a.D₀.X) (t : (Fu.Di Ha.i).La) (τ : E →+* ℂ) (ν : Out.GtPt a.D₀ (epsR ℂ)), (∀ v', -(Fu.Di Ha.i).EF t v' = ξ (Ha.y v')) → GtTanR ν → ν.b = Out.DegPre.zeroT a.D₀ (epsR ℂ) → (∀ x, DlogTan ν x (xiVal τ ξ x)) → AnVec Ha ν (fun j => if ty j = conjEmb τ then (2 * Real.pi * Complex.I)⁻¹ * Ha.P₀ t j else 0) := by
  intro _ E _ _ _ H Dw l Xo c σ _ _ O _ β Y a χ W g ty Fu Ha ξ t τ ν ht hν hb hd
  obtain ⟨nn, hN, -, -, hnn, -, -⟩ := holArc_nilpotent E H Dw l Xo c σ O β Y a χ W g ty Fu Ha
  let b := RingOfIntegers.basis E
  let cf := fun i => τ ((Algebra.traceForm ℚ E).dualBasis (traceForm_nondegenerate ℚ E) (integralBasis E) i)
  have hbar : ∀ u : 𝓞 E, H.bar (H.bar u) = u := fun u => Subtype.ext (by
    change ((H.bar (H.bar u) : 𝓞 E) : E) = (u : E)
    rw [H.bar_eq, H.bar_eq, IsCMField.complexConj_apply_apply])
  have hEF : ∀ i v', -(Fu.Di Ha.i).EF (H.bar (b i) • t) v' = ξ (b i • Ha.y v') := fun i v' => by
    rw [(Fu.Di Ha.i).adj, hbar, ht, map_smul]
  have hr := fun i => (Ha.riemann (H.bar (b i) • t)).1 fun v' hv' => by
    have := hEF i v'
    rwa [hv', smul_zero, map_zero, neg_eq_zero] at this
  have htor : ∀ i (s : ℂ), IsTorusPt (Ha.ex₀ (s • Ha.P₀ (H.bar (b i) • t)))
      (fun x => eTwoPi (s * (ξ (b i • x) : ℤ))) := fun i s => by
    obtain ⟨x, hx, hx'⟩ := (hr i).2 s
    have hxe : x = fun z => eTwoPi (s * (ξ (b i • z) : ℤ)) := funext fun z => by
      obtain ⟨v', rfl⟩ := Ha.y_onto z
      rw [hx', ← hEF]
      congr 1
      push_cast
      ring
    exact hxe ▸ hx
  have hyt : Ha.y t = 0 := ((Ha.riemann t).1 fun v' hv' => by
    have := ht v'
    rwa [hv', map_zero, neg_eq_zero] at this).1
  have hP : ∀ (u : 𝓞 E) j, Ha.P₀ (u • t) j = ty j (u : E) * Ha.P₀ t j := fun u j => by
    have h := (Ha.period (((Ha.T + 1 : ℝ) : ℂ) * Complex.I) (by simp)).1 u t j
    rwa [Ha.Pw_eq, Ha.Pw_eq, hN, hN, hnn t hyt, hnn _ (by rw [map_smul, hyt, smul_zero]), map_zero, smul_zero,
      add_zero, add_zero] at h
  have hz : (fun j => if ty j = conjEmb τ then (2 * Real.pi * Complex.I)⁻¹ * Ha.P₀ t j else 0) =
      ∑ i, ((2 * Real.pi * Complex.I)⁻¹ * cf i) • Ha.P₀ (H.bar (b i) • t) := funext fun j => by
    have h := sum_dual_mul τ (conjEmb (ty j))
    have e : ∀ i, ty j ((H.bar (b i) : 𝓞 E) : E) = conjEmb (ty j) (integralBasis E i) := fun i => by
      rw [H.bar_eq, IsCMField.complexEmbedding_complexConj, integralBasis_apply]
      rfl
    have hc : ty j = conjEmb τ ↔ τ = conjEmb (ty j) := by
      constructor <;> (intro q; rw [q]; ext u; simp [conjEmb])
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hP, e]
    calc _ = (2 * Real.pi * Complex.I)⁻¹ * (if τ = conjEmb (ty j) then 1 else 0) * Ha.P₀ t j := by
          simp only [hc]; split_ifs <;> simp
      _ = _ := by
          rw [← h, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by simp only [cf]; ring
  rw [hz]
  have h0 : (Ha.ex₀ 0).IsZero := (Ha.ker 0).2 ⟨0, map_zero _, (map_zero _).symm⟩
  have hzF : ∀ p : Out.GtPtF a.D₀ ℂ, p.b = Out.DegPre.zeroF a.D₀ ℂ →
      (show Sp ℂ ⟶ _ from p.b.left) = (η[a.D₀.P.A]).left := fun p hp => by
    rw [hp]
    exact (zeroT_left a.D₀ _).trans ((congrArg (· ≫ (η[a.D₀.P.A]).left) tf_hom).trans (Category.id_comp _))
  have hνb : ν.b.left = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ (η[a.D₀.P.A]).left := by
    rw [hb]; exact zeroT_left a.D₀ _
  obtain ⟨g₀, hg₀, hp⟩ := hν
  have hfst : spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ ν.b.left = (Ha.ex₀ 0).b.left := by
    rw [← hp.1, hg₀.1]
    exact (zeroT_left a.D₀ _).trans ((Category.id_comp _).trans (hzF _ h0.1).symm)
  refine ⟨⟨hfst, fun U hU f => ?_⟩, fun x j hj => ?_⟩
  · have hU0 : ⊤ ≤ (show Sp ℂ ⟶ _ from (Ha.ex₀ 0).b.left) ⁻¹ᵁ U :=
      hfst ▸ (ZH.CrdCalc.valR_spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom _ U hU).1
    have hdf : DifferentiableAt ℂ (fun z => valAt' (show Sp ℂ ⟶ _ from (Ha.ex₀ z).b.left) U f) 0 :=
      (Ha.hol_b U f).2.differentiableAt ((Ha.hol_b U f).1.mem_nhds ⟨trivial, hU0⟩)
    have hl : valR (A := DualNumber ℂ) ν.b.left U f = algebraMap ℂ _ (valR (A := ℂ) (η[a.D₀.P.A]).left U f) := by
      rw [hνb]
      exact (ZH.CrdCalc.valR_spMap _ _ U (hzF _ h0.1 ▸ hU0)).2 f
    refine (congrArg TrivSqZeroExt.snd ((ZH.CrdCalc.valR_eq _ U hU f).symm.trans hl)).trans ?_
    rw [map_sum]
    refine Eq.trans rfl (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [map_smul, fderiv_of_exp hdf _ 0 fun s => ?_]
    · simp
    · rw [hzF _ (htor i s).1, hzF _ h0.1]
      simp [eTwoPi]
  · have hL := a.D₀.P.isLB
    obtain ⟨-, hv0⟩ := (isZero_iff _).1 h0
    obtain ⟨hj0, e0⟩ := valR_eq_mul hL (ν.isGen x) ((Ha.ex₀ 0).isGen x)
      (spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) (𝟙 (Sp ℂ)) (fun k => by
        rw [gtφT_eq, ← Category.assoc, hfst]
        exact (gtφT_eq a.D₀ (Ha.ex₀ 0).b x k).symm.trans (Category.id_comp _).symm) 1 (fun z J hJ => by
        have e₁ := (val_corr hJ (hg₀.2 x) (𝟙 _)).trans (val_one _)
        have e₂ := (val_corr hJ (hp.2 x) (𝟙 _)).trans (val_pull hJ _ _ _)
        rw [Category.id_comp] at e₂
        rw [map_one, _root_.one_mul]
        exact congrArg Units.val ((e₂.symm.trans e₁).trans (hv0 x z J hJ).symm)) j (fun z _ => hj trivial)
    have hf : TrivSqZeroExt.fst (valR (A := DualNumber ℂ) (𝟙 _) _ ((ν.s x).s j).val) = chiVal (Ha.ex₀ 0) x j := by
      have := (ZH.CrdCalc.valR_spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom (𝟙 _)
        (LB.wchart a.D₀.P.L (Out.DegPre.gtφT a.D₀ (epsR ℂ) ν.b x) j) hj).2 ((ν.s x).s j).val
      rw [Category.comp_id] at this
      exact this.symm.trans (e0.trans (_root_.one_mul _))
    have hset : ∀ z, (⊤ ≤ LB.wchart a.D₀.P.L (Out.DegPre.gtφ a.D₀ ℂ (Ha.ex₀ z).b x) j) ↔
        ⊤ ≤ (show Sp ℂ ⟶ _ from (Ha.ex₀ z).b.left) ⁻¹ᵁ
          LB.wchart a.D₀.P.L (Out.DegPre.gtφT a.D₀ a.D₀.P.A (𝟙 _) x) j := fun z => by
      have e : Out.DegPre.gtφ a.D₀ ℂ (Ha.ex₀ z).b x =
          fun k => (Ha.ex₀ z).b.left ≫ Out.DegPre.gtφT a.D₀ a.D₀.P.A (𝟙 _) x k :=
        funext fun k => gtφT_eq a.D₀ (Ha.ex₀ z).b x k
      rw [e]
      exact ⟨fun h y _ => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (h trivial) k,
        fun h y _ => Set.mem_iInter.2 fun k => Set.mem_iInter.1 (h trivial) k⟩
    have hdf : DifferentiableAt ℂ (fun z => chiVal (Ha.ex₀ z) x j) 0 := by
      refine (Ha.hol_chi x j).differentiableAt (IsOpen.mem_nhds ?_ hj0)
      simpa only [hset, Set.mem_univ, true_and] using
        (Ha.hol_b (LB.wchart a.D₀.P.L (Out.DegPre.gtφT a.D₀ a.D₀.P.A (𝟙 _) x) j) 0).1
    have hder : ∀ i, fderiv ℂ (fun z => chiVal (Ha.ex₀ z) x j) 0 (Ha.P₀ (H.bar (b i) • t)) =
        2 * Real.pi * Complex.I * (ξ (b i • x) : ℤ) * chiVal (Ha.ex₀ 0) x j := fun i =>
      fderiv_of_exp hdf _ _ fun s => by
        obtain ⟨hb₁, hv₁⟩ := (TorusExt.isTorusPtF_iff_val _ _).1
          ((TorusExt.isTorusPtF_iff_isTorusPt _ _).2 (htor i s))
        have hφ : Out.DegPre.gtφ a.D₀ ℂ (Ha.ex₀ (s • Ha.P₀ (H.bar (b i) • t))).b x =
            Out.DegPre.gtφ a.D₀ ℂ (Ha.ex₀ 0).b x := by rw [(htor i s).1, h0.1]
        exact (valR_eq_mul hL ((Ha.ex₀ (s • Ha.P₀ (H.bar (b i) • t))).isGen x) ((Ha.ex₀ 0).isGen x)
          (𝟙 (Sp ℂ)) (𝟙 (Sp ℂ)) (fun k => by rw [hφ]) _ (fun z J hJ => (hv₁ x z J hJ).trans
            ((_root_.mul_one _).symm.trans (congrArg₂ (fun p q : (Sp ℂ).presheaf.stalk z => p * q) rfl
              (congrArg Units.val (hv0 x z J hJ)).symm))) j
          (by rw [hφ]; exact hj0)).2
    refine TrivSqZeroExt.ext (by simpa using hf) ?_
    rw [hd x j hj, hf, map_sum]
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, map_smul, hder,
      smul_eq_mul, xiVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.two_pi_I_ne_zero
    simp only [cf, b]
    field_simp
end GlobalTheory.ArcQ
