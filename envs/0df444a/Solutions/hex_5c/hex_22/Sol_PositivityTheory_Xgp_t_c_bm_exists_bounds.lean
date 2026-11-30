-- Prove2me | solution 1 for PositivityTheory.Xgp.t_c_bm_exists_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:17:31.036201+00:00
-- url     : https://prove2.me/submissions/0c6e7934-9a53-4021-80a2-ade26520edcc

import Mathlib
import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_5d.hex_21.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_ExistsFlagModelBaseMetric
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_RootOnFund
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_73.hex_ff.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCBmExistsBounds
import Theorems.hex_51.hex_09.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_Btw_mono
import Theorems.hex_4f.hex_ea.Thm_PositivityTheory_Xgp_c_bm_exists_bounds_point
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_TrivRed_mono
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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


section
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
namespace PositivityTheory.Xgp.c_bm_exists_bounds
set_option linter.unusedSectionVars false
section LA
variable {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
end LA
section An
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : Type} [Fintype m] [DecidableEq m]
end An
end PositivityTheory.Xgp.c_bm_exists_bounds
private theorem t_c_bm_exists_bounds_lemma {E : Type} [PseudoMetricSpace E] {s : Set E} (Q : E → ℝ → Prop)
    (hs : IsCompact s) (h : ∀ w₀ ∈ s, ∃ ε > 0, ∃ D : ℝ, ∀ w, dist w w₀ < ε → ∀ C ≥ D, Q w C) :
    ∃ D : ℝ, ∀ w ∈ s, ∀ C ≥ D, Q w C := by
  choose! ε hε D hD using h
  obtain ⟨t, hts, hcov⟩ := hs.elim_nhds_subcover (fun w₀ => Metric.ball w₀ (ε w₀))
    (fun w₀ hw₀ => Metric.ball_mem_nhds w₀ (hε w₀ hw₀))
  refine ⟨∑ w₀ ∈ t, |D w₀|, fun w hw C hC => ?_⟩
  obtain ⟨w₀, hw₀t, hww₀⟩ := Set.mem_iUnion₂.mp (hcov hw)
  apply hD w₀ (hts w₀ hw₀t) w hww₀ C
  calc D w₀ ≤ |D w₀| := le_abs_self _
    _ ≤ ∑ w₀ ∈ t, |D w₀| := Finset.single_le_sum (fun i _ => abs_nonneg (D i)) hw₀t
    _ ≤ C := hC
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
namespace PositivityTheory.Xgp
theorem _root_.solution : ∀ (n p q : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A B : FinHolAtlas n X) (Z Cl U : Set X) (r : X → ℝ) (Γ : X → Matrix (Fin (p + q)) (Fin (p + q)) ℂ), A.Compatible B → (∀ k, Metric.closedBall (0 : Fin n → ℂ) 2 ⊆ (B.chart k).target) → (∀ x, ∃ k, x ∈ (B.chart k).source ∧ B.chart k x ∈ Metric.ball (0 : Fin n → ℂ) 1) → IsClosed Z → IsClosed Cl → IsOpen U → U ⊆ Cl → (∀ x, x ∉ Z → Real.exp 1 ≤ r x) → (∀ (k : Fin B.n) (w₀ : Fin n → ℂ), w₀ ∈ Metric.closedBall (0 : Fin n → ℂ) (3 / 2) → (B.chart k).symm w₀ ∈ Cl → ∃ ε c C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ w : Fin n → ℂ, ‖w - w₀‖ < ε → (B.chart k).symm w ∉ Z → (Γ ((B.chart k).symm w)).PosDef ∧ ((Γ ((B.chart k).symm w))⁻¹ - (c : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ)).PosSemidef ∧ (((C * r ((B.chart k).symm w) : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) - (Γ ((B.chart k).symm w))⁻¹).PosSemidef ∧ ∀ a b, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => Γ ((B.chart k).symm w') a b) w ∧ ‖fderiv ℝ (fun w' => Γ ((B.chart k).symm w') a b) w‖ ≤ C * Real.exp (r ((B.chart k).symm w) / 2)) → (∀ a b, A.SmoothOn (U \ Z) (fun x => (blockG (Γ x) a b).re) ∧ A.SmoothOn (U \ Z) (fun x => (blockG (Γ x) a b).im)) ∧ ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C → (∀ x ∈ Cl \ Z, (((r x ^ C : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) - blockG (Γ x)).PosSemidef ∧ (((r x ^ C : ℝ) : ℂ) • blockG (Γ x) - 1).PosSemidef) ∧ ∀ (a b : Fin (p + q)) (k : Fin B.n), ∀ w ∈ Metric.ball (0 : Fin n → ℂ) (3 / 2), (B.chart k).symm w ∈ Cl \ Z → ‖fderiv ℝ (fun w' => blockG (Γ ((B.chart k).symm w')) a b) w‖ ≤ C * r ((B.chart k).symm w) ^ C * Real.exp (r ((B.chart k).symm w) / 2) := by
  intro n p q X _ _ _ A B Z Cl U r Γ hAB hball2 hcov hZ hCl hU hUCl hr hloc
  have key : ∀ x ∈ U \ Z, ∃ k : Fin B.n, x ∈ (B.chart k).source ∧ ∀ a b,
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w' => blockG (Γ ((B.chart k).symm w')) a b) (B.chart k x) := by
    intro x hx
    obtain ⟨k, hxs, hxb⟩ := hcov x
    refine ⟨k, hxs, ?_⟩
    have hx' : (B.chart k).symm (B.chart k x) = x := (B.chart k).left_inv hxs
    have hw : B.chart k x ∈ Metric.closedBall (0 : Fin n → ℂ) (3 / 2) := by
      rw [Metric.mem_ball] at hxb
      rw [Metric.mem_closedBall]
      linarith
    obtain ⟨ε, c, C, hε, hc, hC, hl⟩ := hloc k _ hw (by rw [hx']; exact hUCl hx.1)
    obtain ⟨hpd, h1, h2, h3⟩ := hl (B.chart k x) (by simpa using hε) (by rw [hx']; exact hx.2)
    obtain ⟨D, hD⟩ := PositivityTheory.Xgp.c_bm_exists_bounds.point (V := Fin n → ℂ) p q hc hC
    exact (hD _ (hr _ (by rw [hx']; exact hx.2)) (fun w' => Γ ((B.chart k).symm w')) (B.chart k x)
      hpd h1 h2 h3).1
  have hsm : ∀ a b, A.SmoothOn (U \ Z) (fun x => (blockG (Γ x) a b).re) ∧
      A.SmoothOn (U \ Z) (fun x => (blockG (Γ x) a b).im) := by
    intro a b
    have gen : ∀ (L : ℂ →L[ℝ] ℝ), A.SmoothOn (U \ Z) (fun x => L (blockG (Γ x) a b)) := by
      intro L j v hv
      obtain ⟨hvt, hvU⟩ := hv
      obtain ⟨k, hxs, hk⟩ := key _ hvU
      have hφ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ((B.chart k) ∘ (A.chart j).symm) v :=
        ((hAB.1 j k v ⟨hvt, hxs⟩).contDiffAt).restrict_scalars ℝ
      have hg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun w' => L (blockG (Γ ((B.chart k).symm w')) a b)) (((B.chart k) ∘ (A.chart j).symm) v) :=
        L.contDiff.contDiffAt.comp _ (hk a b)
      have hev : (fun x => L (blockG (Γ x) a b)) ∘ (A.chart j).symm =ᶠ[nhds v]
          (fun w' => L (blockG (Γ ((B.chart k).symm w')) a b)) ∘ ((B.chart k) ∘ (A.chart j).symm) := by
        filter_upwards [((A.chart j).continuousAt_symm hvt).preimage_mem_nhds
          ((B.chart k).open_source.mem_nhds hxs)] with y hy
        simp only [Function.comp_apply]
        rw [(B.chart k).left_inv hy]
      exact ((hg.comp v hφ).congr_of_eventuallyEq hev).contDiffWithinAt
    exact ⟨gen Complex.reCLM, gen Complex.imCLM⟩
  refine ⟨hsm, ?_⟩
  have hK : ∀ k : Fin B.n, ∃ D : ℝ, ∀ w ∈ Metric.closedBall (0 : Fin n → ℂ) (3 / 2) ∩ (B.chart k).symm ⁻¹' Cl,
      ∀ C ≥ D, (B.chart k).symm w ∉ Z →
      (((((r ((B.chart k).symm w)) ^ C : ℝ) : ℂ) • (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) -
          blockG (Γ ((B.chart k).symm w))).PosSemidef ∧
        ((((r ((B.chart k).symm w)) ^ C : ℝ) : ℂ) • blockG (Γ ((B.chart k).symm w)) - 1).PosSemidef) ∧
      ∀ a b, ‖fderiv ℝ (fun w' => blockG (Γ ((B.chart k).symm w')) a b) w‖ ≤
        C * r ((B.chart k).symm w) ^ C * Real.exp (r ((B.chart k).symm w) / 2) := by
    intro k
    apply t_c_bm_exists_bounds_lemma
    · refine (isCompact_closedBall (0 : Fin n → ℂ) (3 / 2)).of_isClosed_subset ?_ Set.inter_subset_left
      have hsub : Metric.closedBall (0 : Fin n → ℂ) (3 / 2) ⊆ (B.chart k).target :=
        (Metric.closedBall_subset_closedBall (by norm_num)).trans (hball2 k)
      exact ((B.chart k).continuousOn_symm.mono hsub).preimage_isClosed_of_isClosed
        Metric.isClosed_closedBall hCl
    · intro w₀ hw₀
      obtain ⟨ε, c, C, hε, hc, hC, hl⟩ := hloc k w₀ hw₀.1 hw₀.2
      obtain ⟨D, hD⟩ := PositivityTheory.Xgp.c_bm_exists_bounds.point (V := Fin n → ℂ) p q hc hC
      refine ⟨ε, hε, D, fun w hw C' hC' hz => ?_⟩
      obtain ⟨hpd, h1, h2, h3⟩ := hl w (by rw [← dist_eq_norm]; exact hw) hz
      exact (hD _ (hr _ hz) (fun w' => Γ ((B.chart k).symm w')) w hpd h1 h2 h3).2 C' hC'
  choose D hD using hK
  refine ⟨∑ k, |D k|, fun C hC => ?_⟩
  have hDk : ∀ k, D k ≤ C := fun k =>
    (le_abs_self _).trans ((Finset.single_le_sum (fun i _ => abs_nonneg (D i)) (Finset.mem_univ k)).trans hC)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨k, hxs, hxb⟩ := hcov x
    have hx' : (B.chart k).symm (B.chart k x) = x := (B.chart k).left_inv hxs
    have hw : B.chart k x ∈ Metric.closedBall (0 : Fin n → ℂ) (3 / 2) := by
      rw [Metric.mem_ball] at hxb
      rw [Metric.mem_closedBall]
      linarith
    have hm : B.chart k x ∈ Metric.closedBall (0 : Fin n → ℂ) (3 / 2) ∩ (B.chart k).symm ⁻¹' Cl := by
      refine ⟨hw, ?_⟩
      show (B.chart k).symm (B.chart k x) ∈ Cl
      rw [hx']
      exact hx.1
    have := hD k (B.chart k x) hm C (hDk k) (by rw [hx']; exact hx.2)
    rw [hx'] at this
    exact this.1
  · intro a b k w hw hwZ
    have hw' : w ∈ Metric.closedBall (0 : Fin n → ℂ) (3 / 2) := Metric.ball_subset_closedBall hw
    exact (hD k w ⟨hw', hwZ.1⟩ C (hDk k) hwZ.2).2 a b
end PositivityTheory.Xgp
