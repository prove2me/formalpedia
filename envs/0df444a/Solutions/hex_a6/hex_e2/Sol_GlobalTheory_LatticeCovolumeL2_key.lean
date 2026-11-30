-- Prove2me | solution 1 for GlobalTheory.LatticeCovolumeL2.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:32:31.007397+00:00
-- url     : https://prove2.me/submissions/8bec5afa-5429-4273-9e19-eccfd2908e21

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_79.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_HermLinApply
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RiemannFormFramePeriodsEqMajorantStatement
import Definitions.hex_15.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLineBasis
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
import Theorems.hex_0d.hex_bd.Thm_GlobalTheory_LatticeCovolumeL2_riem_inv
import Theorems.hex_9b.hex_4c.Thm_GlobalTheory_LatticeCovolumeL2_polar
import Theorems.hex_b3.hex_7f.Thm_GlobalTheory_LatticeCovolumeL2_cols
import Theorems.hex_ee.hex_4f.Thm_GlobalTheory_LatticeCovolumeL2_card_le
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_LatticeCovolumeL2_mem_span
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_db.hex_d6.Thm_GlobalTheory_LatticeCovolumeL2_det_compl
import Theorems.hex_32.hex_c3.Thm_GlobalTheory_LatticeCovolumeL2_det_gram
import Theorems.hex_8e.hex_b0.Thm_GlobalTheory_LatticeCovolumeL2_exists_line_basis
import Theorems.hex_8a.hex_2b.Thm_GlobalTheory_T_riemann_form_frame_periods_eq_majorant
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_58.Thm_UnipMove_DeltaValuation_maj_smul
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
open GlobalTheory GlobalTheory.LatticeCovolumeL2
namespace GlobalTheory.LatticeCovolumeL2
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (r : ℕ) (U : Unf Xo c σ r) (Uw : UnfWit U) [Algebra (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (Ha : HolArc Y σ a χ W Uw.F) (th : a.D₀.P.L.Sec) (Θ : ThetaDat Ha th) (k : U.Comp) (ξ' : Fin r → E)
    (hG : GoodEmb c σ) (hU : IsUnf U) (hξ : ξ' ≠ 0) (h1 : Module.finrank (𝓞 E) a.D₀.X = 1)
    (w : ℂ) (x : (U.X k).dom) (L : (Fin Uw.g → ℂ) ≃ₗ[ℂ] (Fin Uw.g → ℂ))
    (γ : (Uw.F.Di Ha.i).La ≃ₗ[𝓞 E] (Uw.F.Di (Uw.ik k)).La)
    (hL : ∀ v, Uw.Pm k x (γ v) = L (Ha.Pw w v))
    (hγ : ∀ v v', (Uw.F.Di (Uw.ik k)).EF (γ v) (γ v') = (Uw.F.Di Ha.i).EF v v')
    (t : (Uw.F.Di Ha.i).La) (ht : ∀ v', Ha.y v' = 0 → (Uw.F.Di Ha.i).EF t v' = 0)
    (htξ : (Uw.φ k (γ t) : Fin r → E) = ξ') :
    Fintype.card {k // k ∈ Θ.S} = Module.finrank ℚ E ∧ ∃ b : {k // k ∈ Θ.S} → E,
      (∀ e : E, e • ξ' ∈ (U.X k).Λ ↔ e ∈ Submodule.span ℤ (Set.range b)) ∧
      (((Θ.τ w).map Complex.im).submatrix (fun k : {k // k ∉ Θ.S} => k.1) (fun k : {k // k ∉ Θ.S} => k.1)).det =
        |((Algebra.discr ℚ b : ℚ) : ℝ)| * (∏ τ, (((U.X k).tt ξ' x.1 τ)⁻¹ / 2)) ^ 2 * ((Θ.τ w).map Complex.im).det := by
  let ψ : (Uw.F.Di Ha.i).La →ₗ[𝓞 E] (Fin r → E) :=
    (U.X k).Λ.subtype ∘ₗ (γ.trans (Uw.φ k)).toLinearMap
  have hψ : ∀ v, ψ v = (Uw.φ k (γ v) : Fin r → E) := fun _ => rfl
  have hinj : Function.Injective ψ := Subtype.val_injective.comp (γ.trans (Uw.φ k)).injective
  have hrange : LinearMap.range ψ = (U.X k).Λ := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  have hψt : ψ t = ξ' := htξ
  obtain ⟨hcard, b, hb, hspan⟩ := exists_line_basis ψ hinj
    (fun v => ∀ v', Ha.y v' = 0 → (Uw.F.Di Ha.i).EF v v' = 0)
    (fun k : {k // k ∈ Θ.S} => Θ.bas (Pi.single (.inl k.1) 1))
    (fun c v hv v' hv' => by
      rw [Datum.adj]; exact hv _ (by rw [map_smul, hv', smul_zero]))
    (fun m v hm hv v' hv' => by
      have := hv v' hv'
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hm)
    (mem_span Θ) (card_le Θ h1) t ht (hψt ▸ hξ)
  rw [hψt] at hb hspan
  rw [hrange] at hspan
  refine ⟨hcard, b, hspan, ?_⟩
  obtain ⟨Hm, hR⟩ := (Uw.period k x).2.2.2.2
  have hmaj := (GlobalTheory.T.riemann_form_frame_periods_eq_majorant E H Dw l Xo c σ r U Uw k x Hm hG hU hR).1
  let p : Fin Uw.g → Fin Uw.g → ℂ := fun j => Uw.Pm k x (γ (Θ.bas (Pi.single (.inl j) 1)))
  let q : Fin Uw.g → Fin Uw.g → ℂ := fun j => Uw.Pm k x (γ (Θ.bas (Pi.single (.inr j) 1)))
  have hq : ∀ j, q j = ∑ i, Θ.τ w i j • p i := fun j => by
    simp only [p, q, hL, ← map_smul, ← map_sum]
    congr 1
    exact cols Θ.h (Θ.τ w) _ _ (fun i => (Θ.per w i).1) (fun i => (Θ.per w i).2) j
  have hM := riem_inv Hm (Θ.τ w) p q hq
    (fun i j => by simp [p, hR.2.2, hγ, Θ.sympl, omegaStd])
    (fun i j => by
      simp only [p, q, hR.2.2, hγ, Θ.sympl, omegaStd]
      by_cases hij : i = j <;> simp [Pi.single_apply, hij, eq_comm])
  have hJ := det_compl _ _ hM (· ∈ Θ.S)
  have hQ : ∀ v (e : E), ψ v = e • ξ' → (hermForm Hm (Uw.Pm k x (γ v)) (Uw.Pm k x (γ v))).re =
      ∑ τ : (U.X k).Ψ, Complex.normSq (τ.1 e) * ((U.X k).tt ξ' x.1 τ)⁻¹ := by
    intro v e hv
    rw [hmaj, ← hψ, hv]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have : Data.emb τ.1 (e • ξ') = τ.1 e • Data.emb τ.1 ξ' := by
      ext i; simp [Data.emb]
    rw [this, UnipMove.DeltaValuation.maj_smul, Data.tt, one_div, inv_inv]
    ring
  have hD := det_gram hcard (U.X k).Ψ (U.X k).cmType b (fun τ => ((U.X k).tt ξ' x.1 τ)⁻¹)
    (Matrix.toSquareBlockProp (Matrix.of fun i j => (hermForm Hm (p i) (p j)).re) (· ∈ Θ.S)) (fun i j => by
      have e0 := polar hR.1 (p i.1) (p j.1)
      have e1 := hQ _ _ (hb i)
      have e2 := hQ _ _ (hb j)
      have e3 := hQ (Θ.bas (Pi.single (.inl i.1) 1) + Θ.bas (Pi.single (.inl j.1) 1)) (b i + b j)
        (by rw [map_add, hb i, hb j, add_smul])
      rw [map_add, map_add] at e3
      simp only [p] at e0
      rw [e1, e2, e3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib] at e0
      change (hermForm Hm (p i.1) (p j.1)).re = _
      refine mul_left_cancel₀ (two_ne_zero) (e0.trans ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [map_add, Complex.normSq_add]
      ring)
  rw [← hD]
  convert hJ using 2 <;> first | rfl | congr!
end GlobalTheory.LatticeCovolumeL2
