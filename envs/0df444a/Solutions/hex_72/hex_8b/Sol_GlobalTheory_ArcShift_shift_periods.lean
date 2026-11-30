-- Prove2me | solution 1 for GlobalTheory.ArcShift.shift_periods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:43:49.521832+00:00
-- url     : https://prove2.me/submissions/2a2ca83b-d468-472e-8cca-6b809feea0cf

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_8b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_PrimAn
import Definitions.hex_4e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcEqFlowOrbit
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_54.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CmFieldHostElementAddConjEqOne
import Definitions.hex_4b.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FlowDomainCriterionHolds
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormAnOnOrbit
import Theorems.hex_78.hex_c7.Thm_GlobalTheory_ArcShift_EF_nnB
import Theorems.hex_cb.hex_c9.Thm_GlobalTheory_ArcShift_Pw_nnB
import Theorems.hex_09.hex_7e.Thm_GlobalTheory_ArcShift_y_eq_zero
import Theorems.hex_ae.hex_f0.Thm_GlobalTheory_ArcShift_exists_comb
import Theorems.hex_bb.hex_6b.Thm_GlobalTheory_ArcShift_flow_mem_of_im
import Theorems.hex_7a.hex_0e.Thm_GlobalTheory_ArcShift_rank_one_form
import Theorems.hex_ac.hex_a2.Thm_GlobalTheory_ArcShift_flow_coord
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_0d.hex_dc.Thm_GlobalTheory_AnArc_EF_n_left
import Theorems.hex_2c.hex_b9.Thm_GlobalTheory_AnArc_yLin_surjective
import Theorems.hex_21.hex_73.Thm_GlobalTheory_ArcFlow_map_cc
import Theorems.hex_af.hex_94.Thm_GlobalTheory_ArcFlow_rank_one
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_59.hex_8a.Thm_GlobalTheory_PerMove_map_cc
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_48.hex_8d.Thm_GlobalTheory_RiemMaj_riemann_eq_majorant
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcShift
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r} (Uw : UnfWit U)
namespace GlobalTheory.ArcShift
theorem _root_.solution [Algebra (FractionRing ℂ) ℂ] (hσ : GoodEmb c σ) (hU : IsUnf U) (k : U.Comp) (ξ' : Fin r → E) (hiso : (U.X k).IsIso ξ')
    (x : Frame (U.X k).Ψ r) :
    letI := H.starRing
    ∀ (A : AnArc (𝓞 E)) (gam : (Uw.F.Di (Uw.ik k)).La ≃ₗ[𝓞 E] A.La) (ξ : Module.Dual ℤ A.X),
      OnOrbit Uw k ξ' x A gam ξ → ξ ≠ 0 → Module.finrank (𝓞 E) A.X = 1 →
      ∀ S : A.X →+ A.X →+ ℂ, (∀ y y', S y y' = S y' y) → (∀ (a : 𝓞 E) y y', S (a • y) y' = S y (star a • y')) →
      ∃ T₀ : ℝ, ∀ w : ℂ, T₀ < w.im → ∃ (s : (U.X k).Ψ → ℂ) (hs : (U.X k).flow ξ' s x ∈ (U.X k).dom)
        (h : (Fin Uw.g → ℂ) ≃ₗ[ℂ] A.V), ∀ v, h (Uw.Pm k ⟨_, hs⟩ v) = A.Pw w (gam v) + ((S (gam v).y, 0) : A.V) := by
  letI := H.starRing
  intro A gam ξ ⟨hEF, ⟨t, htξ, ht⟩, T₀, hT₀⟩ hξ hrk S hSs hSa
  obtain ⟨s₁, hs₁, h, hh⟩ := hT₀ (((T₀ + 1 : ℝ) : ℂ) * Complex.I) (by simp)
  set w₁ : ℂ := ((T₀ + 1 : ℝ) : ℂ) * Complex.I
  set x₁ : (U.X k).dom := ⟨_, hs₁⟩ with hx₁
  obtain ⟨tau, W, hW, hWn⟩ := flow_coord Uw hσ hU k ξ' hiso.2.1 x₁
  obtain ⟨n, cf, B, hSB, hB⟩ := exists_comb S
  let y : (Uw.F.Di (Uw.ik k)).La →ₗ[𝓞 E] A.X := A.yLin ∘ₗ gam.toLinearMap
  have hy : Function.Surjective y := A.yLin_surjective.comp gam.surjective
  have hEF' : ∀ u v, (Uw.F.Di (Uw.ik k)).EF (gam.symm u) v = A.EF u (gam v) := fun u v => by
    rw [← hEF, gam.apply_symm_apply]
  let nn : ∀ Bf : LinearMap.BilinForm ℤ A.X, (∀ (a : 𝓞 E) y x, Bf (a • y) x = Bf y (star a • x)) →
      ((Uw.F.Di (Uw.ik k)).La →ₗ[𝓞 E] (Uw.F.Di (Uw.ik k)).La) := fun Bf hBf =>
    gam.symm.toLinearMap ∘ₗ nnB A Bf hBf ∘ₗ gam.toLinearMap
  have hnn : ∀ Bf hBf v v', -(Uw.F.Di (Uw.ik k)).EF (nn Bf hBf v) v' = Bf (y v) (y v') := fun Bf hBf v v' => by
    change -(Uw.F.Di (Uw.ik k)).EF (gam.symm (nnB A Bf hBf (gam v))) v' = _
    rw [hEF', EF_nnB]; rfl
  have hP : ∀ Bf hBf v, h (Uw.Pm k x₁ (nn Bf hBf v)) = A.Pw w₁ (nnB A Bf hBf (gam v)) := fun Bf hBf v => by
    rw [hh]
    exact congrArg _ (gam.apply_symm_apply _)
  have hyt : y t = 0 := y_eq_zero A (gam t) ξ fun u => by
    obtain ⟨v, rfl⟩ := gam.surjective u
    rw [hEF, ht]
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      exact absurd (Subsingleton.elim _ _) hiso.2.2
    · exact h
  obtain ⟨-, -, -, -, Hm, hHm⟩ := Uw.period k x₁
  have hκ := (GlobalTheory.RiemMaj.riemann_eq_majorant E H Dw l Xo c σ r U Uw k x₁ Hm hσ hU hHm).2.1 hr
  obtain ⟨sE, -, hbe, hsp, -, hform⟩ := GlobalTheory.ArcFlow.rank_one (U.X k) (Uw.φ k) _ (Uw.iso k) y hrk hκ hy A.be
    A.be_symm A.be_pos (nn A.be A.be_adj) (hnn _ _)
    (fun θ => ⟨gam.symm (AnArc.La.mk 0 θ.toAddMonoidHom 0), fun v => by rw [hEF', A.EF_n_left]; simp [y]⟩)
    ξ hξ t ht hyt
  have hBa : ∀ i (a : 𝓞 E) y x, B i (a • y) x = B i y (star a • x) := fun i a y x => hB _ _ _ _ (hSa a y x) i
  choose sB hsB hsBf using fun i => rank_one_form (U.X k) (Uw.φ k) _ (Uw.iso k) y hrk hy (B i)
    (fun a b => hB _ _ _ _ (hSs a b) i) (nn (B i) (hBa i)) (hnn _ _) ξ hξ t ht
  rw [htξ] at hform
  simp only [htξ] at hsBf
  obtain ⟨M, hM⟩ := Finite.exists_le fun τ : (U.X k).Ψ => -(∑ i, cf i * τ.1 (sB i)).im / (τ.1 sE).re
  refine ⟨w₁.im + M, fun w hw => ?_⟩
  let s : (U.X k).Ψ → ℂ := fun τ => (w - w₁) * τ.1 sE + ∑ i, cf i * τ.1 (sB i)
  have hs : (U.X k).flow ξ' s x₁.1 ∈ (U.X k).dom := flow_mem_of_im _ hiso x₁.2 s fun τ => by
    have him : (τ.1 sE).im = 0 := by
      have := GlobalTheory.ArcFlow.map_cc τ.1 sE
      rw [hbe.1] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have h1 := (div_le_iff₀ (hsp τ.1)).1 (hM τ)
    have h2 := hsp τ.1
    simp only [s, Complex.add_im, Complex.mul_im, him, Complex.sub_im]
    nlinarith
  have hfl : (U.X k).flow ξ' s x₁.1 = (U.X k).flow ξ' (s + s₁) x := EmbeddingHermitianPairs.flow_flow _ hiso.2.1 _ _ _
  refine ⟨s + s₁, hfl ▸ hs, h, fun v => ?_⟩
  have e0 : (⟨_, hfl ▸ hs⟩ : (U.X k).dom) = ⟨_, hs⟩ := Subtype.ext hfl.symm
  have e1 : Uw.Pm k ⟨_, hs⟩ v = Uw.Pm k x₁ v + (w - w₁) • Uw.Pm k x₁ (nn A.be A.be_adj v) +
      ∑ i, cf i • Uw.Pm k x₁ (nn (B i) (hBa i) v) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hW, hWn sE hbe.1 v _ (hform v)]
    simp only [fun i => hWn (sB i) (hsB i) v _ (hsBf i v) j, s, add_mul, Finset.sum_mul, mul_neg,
      Finset.sum_neg_distrib, _root_.mul_assoc]
    ring
  rw [e0, e1]
  simp only [map_add, map_smul, map_sum, hP, hh]
  refine Prod.ext (AddMonoidHom.ext fun z => ?_) ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      AddMonoidHom.finset_sum_apply, (Pw_nnB A _ _ _ _).1, smul_eq_mul, hSB]
    simp only [AnArc.Pw_fst_apply]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, (Pw_nnB A _ _ _ _).2, smul_zero, Finset.sum_const_zero,
      add_zero]
    simp only [AnArc.Pw_snd]
end GlobalTheory.ArcShift
