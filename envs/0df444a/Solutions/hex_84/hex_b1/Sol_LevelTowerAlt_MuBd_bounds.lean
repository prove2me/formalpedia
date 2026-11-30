-- Prove2me | solution 1 for LevelTowerAlt.MuBd.bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:53:01.587127+00:00
-- url     : https://prove2.me/submissions/43c508ac-141d-4c6f-afaa-295750fdc171

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_d9.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_GramAtLocalLog
import Definitions.hex_96.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ContDiffAtSqrtQuotNormSq
import Definitions.hex_20.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeMetricFramePropertiesStatement
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram
import Definitions.hex_d4.hex_28.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_MuPotentialSmoothOffBoundary
import Theorems.hex_85.hex_9b.Thm_LevelTowerAlt_MuBd_det_pos_pair
import Theorems.hex_a1.hex_d9.Thm_LevelTowerAlt_MuBd_local_form
import Theorems.hex_10.hex_28.Thm_LevelTowerAlt_MuBd_exp_le_logR
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_96.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_isOpen_offBd
import Theorems.hex_8b.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SncPiece_mem_Xo_of_offBd
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_4d.hex_5d.Thm_LevelTowerAlt_MuBd_Gr_of_contDiffAt
import Theorems.hex_f9.hex_eb.Thm_LevelTowerAlt_MuBd_quot_bounds
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_65.hex_17.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_add_7960d46b8ce3
import Theorems.hex_e9.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_IsValueAt_sum_43477de92bb5
import Theorems.hex_62.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_add_a272ea415c83
import Theorems.hex_8f.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_RegularAt_sum_987977a81acd
import Theorems.hex_44.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_eventually_inFrameDomain_80d5c9e6a442
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.MuBd
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements Asymptotics
open scoped ComplexOrder
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W)
namespace LevelTowerAlt.MuBd
theorem _root_.solution (Hd : HodgeData D) (a : Fin D.nCharts) {t₀ : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ)} (ht₀ : ‖t₀‖ ≤ 1 / 2) :
    ∃ C > (0 : ℝ), ∀ᶠ t in 𝓝[offBd D a] t₀, -(C * Real.log ((D.chart a).logR t)) ≤ phMu Hd ((D.chart a).γ t) ∧
      phMu Hd ((D.chart a).γ t) ≤ C ∧ ‖fderiv ℝ (fun s => phMu Hd ((D.chart a).γ s)) t‖ ≤
        C * (D.chart a).logR t ^ C * Real.exp ((D.chart a).logR t / 2) := by
  have hball : t₀ ∈ Metric.ball (0 : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ)) 1 := by
    rw [mem_ball_zero_iff]; linarith
  have hγ : ContinuousAt (D.chart a).γ t₀ := ((D.chart a).analytic t₀ hball).continuousAt
  choose l hdl ε hε c hc C hC hbd using fun τ => (D.h τ).logBound a t₀ ht₀
  obtain ⟨A, S, hA, hS, hinj, hev⟩ := local_form D Hd a hball l hdl
  set L := 𝓝[offBd D a] t₀ with hL
  set R := (D.chart a).logR with hRdef
  have hl : L ≤ 𝓝 t₀ := nhdsWithin_le_nhds
  have hO : ∀ᶠ t in L, t ∈ offBd D a := self_mem_nhdsWithin
  have hR : ∀ᶠ t in L, Real.exp 1 ≤ R t := hO.mono fun t h => exp_le_logR D a h.1
  have hR1 : ∀ᶠ t in L, 1 ≤ R t ∧ 1 ≤ Real.log (R t) ∧ 1 ≤ Real.exp (R t / 2) := hR.mono fun t h => by
    have h1 : 1 ≤ R t := (Real.one_le_exp zero_le_one).trans h
    exact ⟨h1, (Real.le_log_iff_exp_le (by linarith)).2 h, Real.one_le_exp (by linarith)⟩
  have hone : ∀ {g : (Fin (Fintype.card Ψ * D.j * (D.N - D.j)) → ℂ) → ℝ}, (∀ᶠ t in L, 1 ≤ g t) → (fun _ => (1 : ℝ)) =O[L] g := fun {g} h =>
    IsBigO.of_bound 1 (h.mono fun t ht => by
      rw [norm_one, _root_.one_mul]; exact ht.trans (le_abs_self _))
  have hE := hone (hR1.mono fun t h => h.2.2)
  have hev' : ∀ᶠ t in L, _ := (hO.and (hev.filter_mono hl)).mono fun t h =>
    h.2 (SncPiece.mem_Xo_of_offBd D h.1)
  have hq := fun τ => by
    have hdom : ∀ᶠ t in L, InFrameDomain D.y ((D.h τ).chart (l τ)) ((D.h τ).fr (l τ)) ((D.chart a).γ t) :=
      (HermMetricEq.eventually_inFrameDomain hγ (hdl τ)).filter_mono hl
    have hb : ∀ᶠ t in L, _ := ((hO.and hdom).and (hl (Metric.ball_mem_nhds t₀ (hε τ)))).mono fun t h =>
      hbd τ t (mem_ball_iff_norm.1 h.2) (mem_ball_zero_iff.1 h.1.1.1) (SncPiece.mem_Xo_of_offBd D h.1.1) h.1.2
    exact quot_bounds (E := fun t => Real.exp (R t / 2)) D.j_le_N (lt_of_lt_of_le two_pos D.two_le_N) hl hR hE
      (S := S τ) (fun p q => (hS τ p q).of_le (by simp)) (hinj τ)
      (H := fun t => (D.h τ).gram (l τ) ((D.chart a).γ t)) (hc τ) (hC τ)
      (((hO.and hdom).and hb).mono fun t h =>
        ⟨(D.h τ).posDef _ _ (SncPiece.mem_Xo_of_offBd D h.1.1) h.1.2, h.2.1, h.2.2.1⟩)
      (fun p q => (hO.and hdom).mono fun t h =>
        ((D.h τ).smooth a (l τ) t h.1.1 (SncPiece.mem_Xo_of_offBd D h.1) h.2 p q).differentiableAt (by simp))
      (fun p q => IsBigO.of_bound (C τ) (hb.mono fun t h => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h.2.2 p q))
      (hev'.mono fun t h => h.1 τ)
  have gA : Gr L (fun t => Real.log (R t)) (fun t => R t ^ D.N * Real.exp (R t / 2)) A :=
    Gr.of_contDiffAt hl (hone (hR1.mono fun t h => h.2.1))
      (hone (hR1.mono fun t h => one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.1) h.2.2)) (hA.of_le (by simp))
  have g := gA.add (Gr.sum Finset.univ fun τ _ => (hq τ).1)
  choose B hB using fun τ => (hq τ).2
  obtain ⟨C1, hC1⟩ := g.bdd.bound
  obtain ⟨C2, hC2⟩ := g.der.bound
  obtain ⟨C3, hC3⟩ := ((hA.continuousAt.isBigO_one ℝ).mono hl).bound
  have hnb : ∀ᶠ t in L, ∀ᶠ s in 𝓝 t, _ := ((eventually_eventually_nhdsWithin.2 (hev'.mono fun t h => h.2)).and
    hO).mono fun t h => by
      have h1 := h.1
      rwa [(SncPiece.isOpen_offBd D a).nhdsWithin_eq h.2] at h1
  refine ⟨|C1| + |C2| + |C3| + D.N + ∑ τ, |B τ| + 1, by positivity, ?_⟩
  filter_upwards [hC1, hC2, hC3, hnb, hev', hR1, Filter.eventually_all.2 hB] with t h1 h2 h3 h4 h5 h6 h7
  have hs : 0 ≤ ∑ τ, |B τ| := by positivity
  have hN : (0 : ℝ) ≤ D.N := Nat.cast_nonneg _
  have a1 := abs_nonneg C1
  have a2 := abs_nonneg C2
  have a3 := abs_nonneg C3
  refine ⟨?_, ?_, ?_⟩
  · rw [← h5.2, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith [h6.2.1])] at h1
    refine le_trans (neg_le_neg ?_) (abs_le.1 h1).1
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith [h6.2.1])
  · rw [h5.2]
    rw [norm_one, _root_.mul_one, Real.norm_eq_abs] at h3
    have h8 : ∑ τ, (Real.log ((S τ t)ᴴ * (D.h τ).gram (l τ) ((D.chart a).γ t) * S τ t).det.re -
        Real.log (((S τ t)ᴴ * (D.h τ).gram (l τ) ((D.chart a).γ t) * S τ t).submatrix
          (headIdx D.j_le_N) (headIdx D.j_le_N)).det.re) / 2 ≤ ∑ τ, |B τ| := by
      refine Finset.sum_le_sum fun τ _ => ?_
      obtain ⟨p1, p2⟩ := det_pos_pair D.j_le_N (h5.1 τ)
      rw [← Real.log_div p1.ne' p2.ne']
      have h9 := (Real.log_le_self (div_pos p1 p2).le).trans (h7 τ)
      linarith [le_abs_self (B τ), abs_nonneg (B τ)]
    linarith [le_abs_self (A t), le_abs_self C3]
  · rw [Filter.EventuallyEq.fderiv_eq h4]
    refine h2.trans ?_
    have hp : 0 ≤ R t ^ D.N * Real.exp (R t / 2) := mul_nonneg (pow_nonneg (by linarith [h6.1]) _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hp, _root_.mul_assoc]
    refine mul_le_mul (by linarith [le_abs_self C2]) (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hp
      (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h6.1 (by linarith)
end LevelTowerAlt.MuBd
