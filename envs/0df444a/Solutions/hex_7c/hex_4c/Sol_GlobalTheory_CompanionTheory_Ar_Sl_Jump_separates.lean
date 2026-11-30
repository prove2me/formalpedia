-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Jump.separates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:33:28.540862+00:00
-- url     : https://prove2.me/submissions/bf048a13-25e3-4392-9109-fbb2979d11df

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_38.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelThreeSeparatesTangents
import Definitions.hex_c9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBound
import Theorems.hex_83.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_tri_zero
import Theorems.hex_c0.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_dense_ne
import Theorems.hex_06.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_herm_add_right
import Theorems.hex_db.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_herm_smul_right
import Theorems.hex_4a.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_herm_self_ne
import Theorems.hex_d1.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_chi_ne
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_IsTheta_mul
import Theorems.hex_a4.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_fderiv_law
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_68.hex_b8.Thm_GlobalTheory_SCV_analyticAt_of_differentiableOn
import Theorems.hex_e4.hex_7b.Thm_GlobalTheory_exists_linear_increment
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.Jump
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open Filter Topology
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
namespace GlobalTheory.CompanionTheory.Ar.Sl.Jump
theorem _root_.solution {θ : (Fin g → ℂ) → ℂ} (hθ : a.IsTheta 1 θ) (h0 : θ ≠ 0) (c₀ : ℂ) (c : Fin g → ℂ)
    (h : ∀ p q, c₀ * tri θ p q 0 + fderiv ℂ (tri θ p q) 0 c = 0) : c = 0 := by
  have hd : Differentiable ℂ θ := hθ.1
  have han : AnalyticOnNhd ℂ θ Set.univ := fun x _ =>
    SCV.analyticAt_of_differentiableOn (s := Set.univ) hd.differentiableOn univ_mem
  obtain ⟨ho, hden⟩ := dense_ne hd h0
  set U : Set (Fin g → ℂ) := {x | θ x ≠ 0} with hU
  have hder : ∀ p q, fderiv ℂ (tri θ p q) 0 c =
      fderiv ℂ θ p c * θ q * θ (-p - q) + θ p * fderiv ℂ θ q c * θ (-p - q)
        + θ p * θ q * fderiv ℂ θ (-p - q) c := by
    intro p q
    have ht : ∀ x, HasFDerivAt (fun v => θ (v + x)) (fderiv ℂ θ x) 0 := fun x =>
      (hasFDerivAt_comp_add_right x).2 (by simpa using (hd x).hasFDerivAt)
    have e : tri θ p q = ((fun v => θ (v + p)) * fun v => θ (v + q)) * fun v => θ (v + (-p - q)) := by
      funext v
      simp only [tri, Pi.mul_apply]
      congr 2
      abel
    rw [e, (((ht p).mul (ht q)).mul (ht (-p - q))).fderiv]
    simp
    ring
  set f : (Fin g → ℂ) → ℂ := fun x => fderiv ℂ θ x c / θ x with hfdef
  have hf : ∀ p ∈ U, ∀ q ∈ U, -p - q ∈ U → c₀ + f p + f q + f (-p - q) = 0 := by
    intro p hp q hq hpq
    have hp' : θ p ≠ 0 := hp
    have hq' : θ q ≠ 0 := hq
    have hpq' : θ (-p - q) ≠ 0 := hpq
    have := h p q
    rw [hder, tri_zero] at this
    simp only [hfdef]
    field_simp
    linear_combination this
  obtain ⟨a₀, ha₀⟩ := hden.nonempty
  have ha₀' : θ a₀ ≠ 0 := ha₀
  have hdf : DifferentiableAt ℂ f a₀ := by
    simp only [hfdef, div_eq_mul_inv]
    exact (((han a₀ trivial).fderiv.differentiableAt).clm_apply (differentiableAt_const c)).mul
      ((hd a₀).inv ha₀')
  obtain ⟨L, hL⟩ := GlobalTheory.exists_linear_increment ho hden hf ha₀ hdf
  have hlat : ∀ l : a.u.Λ, L l = Real.pi * a.herm c l := by
    intro l
    have hne : θ (a₀ + l) ≠ 0 := by
      rw [hθ.2 l a₀, pow_one]
      exact mul_ne_zero (mul_ne_zero (chi_ne a l) (Complex.exp_ne_zero _)) ha₀'
    rw [← hL a₀ l ha₀ hne]
    have := fderiv_law a hθ l a₀ c
    simp only [hfdef]
    field_simp
    linear_combination this
  let M : (Fin g → ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun v => Real.pi * a.herm c v
      map_add' := fun x y => by rw [herm_add_right]; ring
      map_smul' := fun r x => by
        have : r • x = (r : ℂ) • x := by
          funext j
          simp
        rw [this, herm_smul_right]
        simp
        ring }
  have hM : (L : (Fin g → ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ = M :=
    LinearMap.ext_on a.u.full fun x hx => hlat ⟨x, hx⟩
  have hLM : ∀ v, L v = Real.pi * a.herm c v := fun v => LinearMap.congr_fun hM v
  by_contra hc
  have h1 := hLM (Complex.I • c)
  rw [map_smul, hLM, herm_smul_right, smul_eq_mul] at h1
  have h2 : (2 * Complex.I * Real.pi) * a.herm c c = 0 := by
    have : star Complex.I = -Complex.I := by simp
    rw [this] at h1
    linear_combination h1
  have h3 : (2 * Complex.I * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact herm_self_ne a hc ((mul_eq_zero.1 h2).resolve_left h3)
end GlobalTheory.CompanionTheory.Ar.Sl.Jump
