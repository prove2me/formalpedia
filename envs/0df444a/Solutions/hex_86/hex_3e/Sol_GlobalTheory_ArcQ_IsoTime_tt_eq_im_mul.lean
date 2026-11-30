-- Prove2me | solution 1 for GlobalTheory.ArcQ.IsoTime.tt_eq_im_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:04.694677+00:00
-- url     : https://prove2.me/submissions/b87d3ca7-6544-4417-bc71-59a9013db5cb

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_6b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorant
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfSumSq
import Theorems.hex_f7.hex_59.Thm_GlobalTheory_ArcQ_IsoTime_trace_mul_pairE
import Theorems.hex_4b.hex_55.Thm_GlobalTheory_ArcQ_IsoTime_pairE_smul
import Theorems.hex_80.hex_55.Thm_GlobalTheory_ArcQ_IsoTime_re_herm_eq
import Theorems.hex_4c.hex_92.Thm_GlobalTheory_ArcQ_IsoTime_herm_nsmul
import Theorems.hex_9b.hex_e4.Thm_GlobalTheory_ArcQ_IsoTime_emb_cc
import Theorems.hex_9c.hex_24.Thm_GlobalTheory_ArcQ_IsoTime_maj_smul
import Theorems.hex_f0.hex_65.Thm_GlobalTheory_ArcQ_IsoTime_trace_cm
import Theorems.hex_f5.hex_75.Thm_GlobalTheory_ArcQ_IsoTime_exists_den
import Theorems.hex_b4.hex_20.Thm_GlobalTheory_ArcQ_IsoTime_eq_zero_of_sum_sq
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_ArcQ_holArc_nilpotent
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_48.hex_8d.Thm_GlobalTheory_RiemMaj_riemann_eq_majorant
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_f8.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_FD_FlowMajorantFlags_maj_smul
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val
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
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.IsoTime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ArcQ.IsoTime
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (Ha : HolArc Y σ a χ W Uw.F) (k : U.Comp) (ξ : Module.Dual ℤ a.D₀.X) (ξ' : Fin r → E) (sE : E) (w : ℂ) (x : (U.X k).dom) (L : (Fin Uw.g → ℂ) ≃ₗ[ℂ] (Fin Uw.g → ℂ)) (γ : (Uw.F.Di Ha.i).La ≃ₗ[𝓞 E] (Uw.F.Di (Uw.ik k)).La), GoodEmb c σ → IsUnf U → NormOne Ha → Ha.T < w.im → Module.finrank (𝓞 E) a.D₀.X = 1 → ξ ≠ 0 → IsBePar ξ a.be sE → (∀ v, Uw.Pm k x (γ v) = L (Ha.Pw w v)) → (∀ v v', (Uw.F.Di (Uw.ik k)).EF (γ v) (γ v') = (Uw.F.Di Ha.i).EF v v') → (∃ t, (∀ v', -(Uw.F.Di Ha.i).EF t v' = ξ (Ha.y v')) ∧ (Uw.φ k (γ t) : Fin r → E) = ξ') → ∀ τ, (U.X k).tt ξ' x.1 τ = w.im * (τ.1 sE).re := by
  intro E _ _ _ H Dw l Xo c σ r U Uw _ _ O _ β Y a χ W Ha k ξ ξ' sE w x L γ hG hU hN hw _ hξ hs hL hE ⟨t, ht, htξ⟩ τ₀
  obtain ⟨nn, hn1, hn2, hn3, hn4, -, -⟩ := GlobalTheory.ArcQ.holArc_nilpotent E H Dw l Xo c σ O β Y a χ W _ _ Uw.F Ha
  obtain ⟨-, -, -, hsp, Hm, hH⟩ := Ha.period w hw
  obtain ⟨-, -, -, -, Hm', hH'⟩ := Uw.period k x
  have hmaj := (GlobalTheory.RiemMaj.riemann_eq_majorant E H Dw l Xo c σ r U Uw k x Hm' hG hU hH').1
  have hre : ∀ u, (hermForm Hm (Ha.Pw w u) (Ha.Pw w u)).re =
      ∑ τ, (U.X k).c τ * (U.X k).maj x.1 τ (Data.emb τ.1 (Uw.φ k (γ u) : Fin r → E)) := by
    intro u
    rw [← hmaj, hL]
    refine (re_herm_eq (Ha.Pw w) hsp Hm Hm' L.toLinearMap (fun u v => ?_) _).symm
    simp only [LinearEquiv.coe_coe]
    rw [← hL, ← hL, hH'.2.2, hH.2.2, hE]
  set M : (U.X k).Ψ → ℝ := fun τ => (U.X k).c τ * (U.X k).maj x.1 τ (Data.emb τ.1 ξ') with hM
  have hreal : ∀ τ : E →+* ℂ, τ sE = ((τ sE).re : ℂ) := fun τ => by
    have := emb_cc τ sE
    rw [hs.1] at this
    exact (Complex.conj_eq_iff_re.1 this.symm).symm
  have hcc : ∀ z : E, Algebra.trace ℚ E (cc z) = Algebra.trace ℚ E z := fun z => by
    have : ((Algebra.trace ℚ E (cc z) : ℚ) : ℝ) = ((Algebra.trace ℚ E z : ℚ) : ℝ) := by
      rw [trace_cm (U.X k), trace_cm (U.X k)]
      simp only [emb_cc, Complex.conj_re]
    exact_mod_cast this
  have key : ∀ v, ∑ τ : (U.X k).Ψ, ‖τ.1 (pairE ξ (Ha.y v))‖ ^ 2 *
      ((τ.1 sE).re ^ 2 * M τ * w.im - (τ.1 sE).re) = 0 := by
    intro v
    set p : E := pairE ξ (Ha.y v) with hp
    obtain ⟨m, hm, hi⟩ := exists_den (2 * sE * p)
    set b : 𝓞 E := ⟨_, hi⟩ with hb
    have hbE : (b : E) = m • (2 * sE * p) := rfl
    have h1 : m • nn v = b • t := by
      apply (Uw.F.Di Ha.i).unimod.1
      ext v'
      have e1 := hn2 v v'
      have e2 := ht (H.bar b • v')
      rw [← (Uw.F.Di Ha.i).adj, Ha.y.map_smul] at e2
      have e3 := trace_mul_pairE ξ (H.bar b) (Ha.y v')
      have e4 := hs.2 (Ha.y v) (Ha.y v')
      rw [← hcc, H.bar_eq] at e3
      have e5 : cc (IsCMField.complexConj E (b : E) * pairE ξ (Ha.y v')) =
          m • (2 * sE * p * cc (pairE ξ (Ha.y v'))) := by
        unfold cc
        rw [map_mul, IsCMField.complexConj_apply_apply, hbE, smul_mul_assoc]
      rw [e5, map_zsmul, hp, e4, ← e2, ← e1] at e3
      have : (((Uw.F.Di Ha.i).EF (m • nn v) v' : ℤ) : ℚ) = (((Uw.F.Di Ha.i).EF (b • t) v' : ℤ) : ℚ) := by
        rw [map_zsmul, LinearMap.smul_apply]
        simp only [zsmul_eq_mul, smul_eq_mul] at e3 ⊢
        push_cast at e3 ⊢
        linarith
      exact_mod_cast this
    have h2 : Ha.N v = Ha.Pw w (nn v) := by
      rw [Ha.Pw_eq, hn1 (nn v), hn4 _ (hn3 v), map_zero, smul_zero, add_zero, hn1]
    have h3 := hre (m • nn v)
    rw [map_zsmul, herm_nsmul, ← h2, h1] at h3
    have h4 : ∀ τ : (U.X k).Ψ, (U.X k).c τ * (U.X k).maj x.1 τ (Data.emb τ.1 (Uw.φ k (γ (b • t)) : Fin r → E)) =
        (m : ℝ) ^ 2 * (4 * (τ.1 sE).re ^ 2 * ‖τ.1 p‖ ^ 2 * M τ) := by
      intro τ
      have : Data.emb τ.1 (Uw.φ k (γ (b • t)) : Fin r → E) = τ.1 (b : E) • Data.emb τ.1 ξ' := by
        rw [map_smul, map_smul, Submodule.coe_smul, htξ]
        ext i
        simp only [Data.emb, Pi.smul_apply, smul_eq_mul, ← map_mul]
        rfl
      rw [this, maj_smul, hbE, map_zsmul, zsmul_eq_mul, map_mul, map_mul, hreal τ.1]
      simp only [norm_mul, mul_pow, Complex.norm_intCast, sq_abs, Complex.norm_real, Real.norm_eq_abs, map_ofNat,
        Complex.norm_ofNat, Complex.ofReal_re, hM]
      ring
    simp only [h4, ← Finset.mul_sum] at h3
    have hm' : (m : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
    have h5 := mul_left_cancel₀ hm' h3
    have h6 := hN w hw Hm hH v
    have h7 : ((a.be (Ha.y v) (Ha.y v) : ℤ) : ℝ) = ∑ τ : (U.X k).Ψ, 4 * ‖τ.1 p‖ ^ 2 * (τ.1 sE).re := by
      have := congrArg (fun q : ℚ => (q : ℝ)) (hs.2 (Ha.y v) (Ha.y v))
      simp only [Rat.cast_intCast] at this
      rw [← this, trace_cm (U.X k)]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← hp, mul_assoc, map_mul, map_mul, map_mul, emb_cc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        hreal τ.1, map_ofNat]
      have e : (2 : ℂ) * ((τ.1 sE).re : ℂ) * ((‖τ.1 p‖ ^ 2 : ℝ) : ℂ) =
          ((2 * (τ.1 sE).re * ‖τ.1 p‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.ofReal_re, Complex.ofReal_re]
      ring
    rw [h5, h7, Finset.sum_mul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h6
    refine mul_left_cancel₀ (four_ne_zero) ?_
    rw [mul_zero, ← h6, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ => by ring
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, ξ y₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hξ (LinearMap.ext hc)
  obtain ⟨v₀, rfl⟩ := Ha.y_onto y₀
  have hp0 : (pairE ξ (Ha.y v₀) : E) ≠ 0 := fun h0 => hy₀ (by
    have := trace_mul_pairE ξ (1 : 𝓞 E) (Ha.y v₀)
    rw [h0, mul_zero, map_zero, one_smul] at this
    exact_mod_cast this.symm)
  have hs0 : sE ≠ 0 := fun h0 => by
    have e1 := a.be_pos (Ha.y v₀) (fun h => hy₀ (by rw [h, map_zero]))
    have e2 := hs.2 (Ha.y v₀) (Ha.y v₀)
    rw [h0] at e2
    simp only [mul_zero, zero_mul, map_zero] at e2
    have : a.be (Ha.y v₀) (Ha.y v₀) = 0 := by exact_mod_cast e2.symm
    omega
  have hfin := eq_zero_of_sum_sq (U.X k) (fun τ => ‖τ.1 (pairE ξ (Ha.y v₀))‖ ^ 2 *
      ((τ.1 sE).re ^ 2 * M τ * w.im - (τ.1 sE).re)) (fun b => by
    rw [← key (b • v₀)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, pairE_smul, map_mul, norm_mul]
    ring) τ₀
  have hs1 : (τ₀.1 sE).re ≠ 0 := fun h0 => by
    have := hreal τ₀.1
    rw [h0] at this
    exact hs0 ((map_eq_zero τ₀.1).1 (by simpa using this))
  have hq := (mul_eq_zero.1 hfin).resolve_left
    (pow_ne_zero _ (norm_ne_zero_iff.2 ((map_ne_zero τ₀.1).2 hp0)))
  have hq' : M τ₀ * (w.im * (τ₀.1 sE).re) = 1 := by
    apply mul_left_cancel₀ hs1
    linear_combination hq
  change 1 / M τ₀ = _
  rw [one_div]
  exact (eq_inv_of_mul_eq_one_right hq').symm
end GlobalTheory.ArcQ.IsoTime
