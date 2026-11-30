-- Prove2me | solution 1 for SheetDecomposition.analyticAt_of_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:44:44.177158+00:00
-- url     : https://prove2.me/submissions/3f01878c-c99d-435f-9abb-9fb33a04e904

import Definitions.hex_b4.hex_3f.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifDefsB
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Theorems.hex_8c.hex_98.Thm_SheetDecomposition_analyticAt_det
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.TangentOrigin
namespace SheetDecomposition
theorem _root_.solution {n g : ℕ} (w : (Fin n → ℂ) → Fin g → ℂ) (t₀ : Fin n → ℂ)
    (h : ∀ z : Fin g → ℂ, z ≠ 0 → ∃ (Λ : (Fin n → ℂ) → (Fin g → ℂ) →ₗ[ℂ] ℂ) (r : (Fin n → ℂ) → ℂ),
      (∀ u, AnalyticAt ℂ (fun t => Λ t u) t₀) ∧ AnalyticAt ℂ r t₀ ∧ (∀ᶠ t in 𝓝 t₀, Λ t (w t) = r t) ∧ Λ t₀ z ≠ 0) :
    AnalyticAt ℂ w t₀ := by
  classical
  let S : Set ((Fin g → ℂ) →ₗ[ℂ] ℂ) := {μ | ∃ (Λ : (Fin n → ℂ) → (Fin g → ℂ) →ₗ[ℂ] ℂ) (r : (Fin n → ℂ) → ℂ),
      (∀ u, AnalyticAt ℂ (fun t => Λ t u) t₀) ∧ AnalyticAt ℂ r t₀ ∧ (∀ᶠ t in 𝓝 t₀, Λ t (w t) = r t) ∧ Λ t₀ = μ}
  have hS : Submodule.span ℂ S = ⊤ := Submodule.span_eq_top_of_ne_zero fun z hz => by
    obtain ⟨Λ, r, h1, h2, h3, h4⟩ := h z hz
    exact ⟨Λ t₀, ⟨Λ, r, h1, h2, h3, rfl⟩, h4⟩
  have hall : ∀ μ, μ ∈ S := fun μ => by
    have hμ : μ ∈ Submodule.span ℂ S := hS ▸ Submodule.mem_top
    induction hμ using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨fun _ => 0, fun _ => 0, fun _ => analyticAt_const, analyticAt_const, by simp, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨Λ, r, h1, h2, h3, rfl⟩ := hx
      obtain ⟨Λ', r', h1', h2', h3', rfl⟩ := hy
      refine ⟨fun t => Λ t + Λ' t, fun t => r t + r' t, fun u => (h1 u).add (h1' u), h2.add h2', ?_, rfl⟩
      filter_upwards [h3, h3'] with t a b
      rw [LinearMap.add_apply, a, b]
    | smul c x _ hx =>
      obtain ⟨Λ, r, h1, h2, h3, rfl⟩ := hx
      refine ⟨fun t => c • Λ t, fun t => c * r t, fun u => analyticAt_const.mul (h1 u), analyticAt_const.mul h2, ?_, rfl⟩
      filter_upwards [h3] with t a
      rw [LinearMap.smul_apply, a, smul_eq_mul]
  choose Λ r h1 h2 h3 h4 using fun k : Fin g => hall (LinearMap.proj k)
  let M : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun t => Matrix.of fun k l => Λ k t (Pi.single l 1)
  have hM : ∀ t x k, (M t *ᵥ x) k = Λ k t x := fun t x k => by
    rw [LinearMap.pi_apply_eq_sum_univ (Λ k t) x]
    show ∑ l, M t k l * x l = _
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : (fun j => if l = j then (1 : ℂ) else 0) = Pi.single l 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [e, smul_eq_mul, mul_comm]
    rfl
  have hM0 : M t₀ = 1 := by
    ext k l
    simp [M, h4, Pi.single_apply, Matrix.one_apply]
  have hd : AnalyticAt ℂ (fun t => (M t).det) t₀ := analyticAt_det fun a b => h1 a _
  have hd0 : (M t₀).det ≠ 0 := by rw [hM0]; simp
  refine analyticAt_pi_iff.2 fun k => ?_
  have hc : AnalyticAt ℂ (fun t => ((M t).updateCol k fun i => r i t).det) t₀ := analyticAt_det fun a b => by
    by_cases hb : b = k
    · subst hb
      simpa using h2 a
    · simp only [Matrix.updateCol_ne hb]
      exact h1 a (Pi.single b 1)
  refine (hc.div hd hd0).congr ?_
  filter_upwards [Filter.eventually_all.2 h3, hd.continuousAt.eventually_ne hd0] with t ht hne
  have e1 : (fun i => r i t) = M t *ᵥ w t := funext fun i => by rw [hM, ht]
  have e2 : (M t).cramer (M t *ᵥ w t) = (M t).det • w t := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have e3 := congrFun e2 k
  rw [Matrix.cramer_apply] at e3
  show ((M t).updateCol k fun i => r i t).det / (M t).det = w t k
  rw [e1, e3, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hne]
end SheetDecomposition
