-- Prove2me | solution 1 for GlobalTheory.GeneratorNorm.theta_l2_positive_and_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:46:49.910135+00:00
-- url     : https://prove2.me/submissions/6fbf3033-4aef-4c39-816b-930b3b2144fc

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2FamilyUniformCompare
import Theorems.hex_48.hex_50.Thm_GlobalTheory_GeneratorNorm_frames_eq
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_GeneratorNorm_norm_factor
import Theorems.hex_35.hex_b9.Thm_GlobalTheory_GeneratorNorm_density
import Theorems.hex_91.hex_b8.Thm_GlobalTheory_GeneratorNorm_mean_pos_and_scale
import Theorems.hex_6d.hex_5a.Thm_GlobalTheory_GeneratorNorm_fibLift_fst
import Theorems.hex_3c.hex_21.Thm_GlobalTheory_GeneratorNorm_fibLift_snd
import Theorems.hex_fc.hex_d9.Thm_GlobalTheory_GeneratorNorm_isHolTo_fibLift
import Theorems.hex_e4.hex_7f.Thm_GlobalTheory_GeneratorNorm_over_of_snd
import Theorems.hex_81.hex_62.Thm_GlobalTheory_GeneratorNorm_ex_periodic
import Theorems.hex_ce.hex_95.Thm_GlobalTheory_GeneratorNorm_chart_iff
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_GeneratorNorm_sec_eq_of_secBC
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e2.hex_f4.Thm_GlobalTheory_CM_HermWeil_hermForm_eq_of_im
import Theorems.hex_d1.hex_3e.Thm_GlobalTheory_ExpUniqFamily_isHolTo_ex
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_15.hex_e1.Thm_GlobalTheory_familyUnif_exp_unique
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_sec_values_complex_fibre
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_top_le_preimage_iff_mem
import Theorems.hex_c8.hex_5f.Thm_P2M_GlobalTheory_top_le_preimage_of_valAt__ne_zero_a6acb076de42
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.mem_prodLpLattice
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.GeneratorNorm
namespace GlobalTheory.GeneratorNorm
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (i i' : Fin Fu.n) (Pm : (Fu.Di i).La →+ (Fin g → ℂ)) (Pm' : (Fu.Di i').La →+ (Fin g → ℂ)) (y y' : FrPt Xo c (CAt σ)) (G : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) (CAt σ)) (s : CAt σ) (v v' : ℝ), IsPeriod (Fu.Di i) ty Pm → IsPeriod (Fu.Di i') ty Pm' → y.x = Fu.u i Pm → y'.x = Fu.u i' Pm' → FrChg G s y y' → IsThetaL2NormSquared Fu i Pm y v → IsThetaL2NormSquared Fu i' Pm' y' v' → 0 < v ∧ v' = ‖toC s‖ ^ 2 * v := by
  intro _ laws2 E _ _ _ H Dw l Xo c σ g ty Fu i i' Pm Pm' y y' G s v v' hP hP' hy hy' ⟨hx, _, hBC⟩
    ⟨Hm, χ, fr, θ, Fd, hH, _, him, d, n, cp, o, p, hθ, hF, hv⟩
    ⟨Hm', χ', fr', θ', Fd', hH', _, him', d', n', cp', o', p', hθ', hF', hv'⟩
  obtain ⟨x, _, _, _, _, _, sc, gen⟩ := y
  obtain ⟨x', _, _, _, _, _, sc', gen'⟩ := y'
  dsimp only at hx hBC hy hy' o o' hθ hθ'
  subst hx
  obtain ⟨h, gam, hex, hg, hEF, -⟩ := familyUnif_exp_unique E H Dw l Xo _ g ty Fu i i' Pm Pm' hP hP' (hy.symm.trans hy')
  obtain ⟨sv, sg, -⟩ := sec_values_complex_fibre laws2.secTwist E H Dw l Xo x' sc
  have hs := sec_eq_of_secBC (x := x') hBC
  have hHH : ∀ z w, hermForm Hm' (h z) (h w) = hermForm Hm z w := fun z w =>
    CM.HermWeil.hermForm_eq_of_im Hm' Hm h.toLinearMap h.toLinearMap LinearMap.id LinearMap.id hP.2.2.2.1 hP.2.2.2.1
      (by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        show (hermForm Hm' (h (Pm a)) (h (Pm b))).im = (hermForm Hm (Pm a) (Pm b)).im
        rw [← hg, ← hg, him', him, hEF]) z w
  have hol := ExpUniqFamily.isHolTo_ex Fu i Pm hP
  have per := ex_periodic Fu i Pm hP
  have ov : ∀ z, (Fu.ex i Pm z).left ≫ Xo.univ.t.G.hom = x' := fun z => (Over.w (Fu.ex i Pm z)).trans hy.symm
  let U : Xo.univ.t.PP.L.ι → (Fin g → ℂ) → Prop := fun j z => ⊤ ≤ (Fu.ex i Pm z).left ⁻¹ᵁ Xo.univ.t.PP.L.U j
  have Uo : ∀ j, IsOpen {z | U j z} := fun j => by
    simpa only [Set.mem_univ, true_and] using (hol (Xo.univ.t.PP.L.U j) 0).1
  have Uc : ∀ z, ∃ j, U j z := fun z => by
    have := Xo.univ.t.PP.isLB.cover.ge (Set.mem_univ ((Fu.ex i Pm z).left (default : PrimeSpectrum ℂ)))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 this
    exact ⟨j, (top_le_preimage_iff_mem _ _).2 hj⟩
  have Up : ∀ j z a, U j z → U j (z + Pm a) := fun j z a hz => by
    simp only [U, per]
    exact hz
  have U' : ∀ j z, U j z → ⊤ ≤ (Fu.ex i' Pm' (h z)).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := fun j z hz => by
    rw [hex]
    exact hz
  have q : ∀ a j z, U j z → ‖fr j z‖ = Real.exp (Real.pi * (hermForm Hm z (Pm a)).re +
      Real.pi / 2 * (hermForm Hm (Pm a) (Pm a)).re) * ‖fr j (z + Pm a)‖ := fun a j z hz => by
    rw [(p a j z).2 hz, norm_mul, norm_mul, (p a j z).1, _root_.one_mul, norm_factor]
  have hfr : ∀ j z, U j z → fr' j (h z) = fr j z :=
    frames_eq Pm hP.2.2.1 hP.2.2.2.1 U Uo Uc Up
      (fun j j' z => valAt' (Fu.ex i Pm z).left (Xo.univ.t.PP.L.U j ⊓ Xo.univ.t.PP.L.U j') (Xo.univ.t.PP.L.g j j').val)
      fr (fun j z => fr' j (h z)) _ d
      (fun j => (d' j).comp h.toContinuousLinearEquiv.differentiable.differentiableOn (U' j)) n
      (fun j j' z h1 h2 => cp j j' z (le_inf h1 h2))
      (fun j j' z h1 h2 => by
        have := cp' j j' (h z) (le_inf (U' j z h1) (U' j' z h2))
        rwa [hex] at this)
      (fun j hj => by
        have h0 := U' j 0 hj
        rw [map_zero] at h0
        show fr' j (h 0) = _
        rw [map_zero, o' j h0, o j hj])
      q
      (fun a j z hz => by
        show ‖fr' j (h z)‖ = _ * ‖fr' j (h (z + Pm a))‖
        rw [(p' (gam a) j (h z)).2 (U' j z hz), norm_mul, norm_mul, (p' (gam a) j (h z)).1, _root_.one_mul,
          norm_factor, hg, hHH, hHH, map_add])
  let pt : (Fin g → ℂ) → (Sp ℂ ⟶ Gx (S := ℂ) x') := fun z => fibLift x' _ (ov z)
  have holp : IsHolTo Set.univ pt := isHolTo_fibLift x' _ ov hol
  let S : Xo.univ.t.PP.L.ι → (Fin g → ℂ) → ℂ := fun j z =>
    valAt' (pt z) ((PPx (S := ℂ) x').U (fun _ => j)) (sc.f (fun _ => j))
  have hS : ∀ j z, U j z → S j z = θ z * fr j z := fun j z hz =>
    hθ j z (pt z) (fibLift_fst _ _ _) (fibLift_snd _ _ _) hz
  obtain ⟨hc, hper⟩ := density Pm hH U Uo Uc Up fr S θ d
    (fun j => (holp _ _).2.mono fun z hz => ⟨trivial, (chart_iff x' (pt z) j (fibLift_fst _ _ _)).2 hz⟩)
    n q (fun a j z => by simp only [S, pt, per]) hS
  have hθθ : ∀ z, θ' (h z) = toC s * θ z := fun z => by
    obtain ⟨j, hj⟩ := Uc z
    have h1 := hθ' j (h z) (pt z) ((fibLift_fst _ _ _).trans (hex z).symm) (fibLift_snd _ _ _) (U' j z hj)
    have h2 := sv (toC s) (fun _ => j) (pt z) (fibLift_snd _ _ _)
    rw [hfr j z hj] at h1
    refine mul_right_cancel₀ (n j z hj) ?_
    rw [← h1, _root_.mul_assoc, ← hS j z hj]
    exact (congrArg _ (hs _)).trans h2
  rw [← hv, ← hv']
  refine mean_pos_and_scale Pm.range Pm'.range hP.2.2.1 hP'.2.2.1 hP.2.2.2.1 hP'.2.2.2.1 h (fun z => ⟨?_, ?_⟩) hF hF' _ hc
    (fun z => by positivity) ?_ ?_ (fun z => ?_)
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := gam.surjective b
    exact ⟨a, h.injective ((hg a).symm.trans hb)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨gam a, hg a⟩
  · obtain ⟨J, r, hr, hne⟩ := sg.1 gen
    obtain ⟨j, rfl⟩ : ∃ j, J = fun _ => j := ⟨J 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    obtain ⟨z, hz⟩ := Fu.ex_onto i Pm hP (Over.homMk (r ≫ gxFst (S := ℂ) x') ((over_of_snd x' r hr).trans hy))
    have hz' : r ≫ gxFst (S := ℂ) x' = (Fu.ex i Pm z).left := by rw [hz]; rfl
    have hU := (chart_iff x' r j hz').1 (top_le_preimage_of_valAt'_ne_zero _ hne)
    have h1 := hθ j z r hz' hr hU
    have h2 : θ z ≠ 0 := left_ne_zero_of_mul (h1 ▸ hne)
    exact ⟨z, by positivity⟩
  · rintro _ ⟨a, rfl⟩ z
    exact hper a z
  · show ‖θ' (h z)‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm' (h z) (h z)).re) = _
    rw [hθθ, hHH, norm_mul, mul_pow, _root_.mul_assoc]
end GlobalTheory.GeneratorNorm
