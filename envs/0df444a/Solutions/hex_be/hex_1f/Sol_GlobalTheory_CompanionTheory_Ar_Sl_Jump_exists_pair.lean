-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Jump.exists_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:44:47.586474+00:00
-- url     : https://prove2.me/submissions/6849851a-00ed-48cd-beca-0352fe045af6

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_38.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelThreeSeparatesTangents
import Definitions.hex_c9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBound
import Theorems.hex_83.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_tri_zero
import Theorems.hex_c0.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_dense_ne
import Theorems.hex_6d.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_IsTheta_lin
import Theorems.hex_e2.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_isTheta_tri
import Theorems.hex_7c.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_separates
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_exists_mem_four_of_open_dense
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
theorem _root_.solution {θ : (Fin g → ℂ) → ℂ} (hθ : a.IsTheta 1 θ) (h0 : θ ≠ 0) {v : Fin g → ℂ} (hv : v ≠ 0) :
    ∃ s₀ s₁ : (Fin g → ℂ) → ℂ, a.IsTheta 3 s₀ ∧ a.IsTheta 3 s₁ ∧ s₀ 0 ≠ 0 ∧ s₁ 0 = 0 ∧ fderiv ℂ s₁ 0 v ≠ 0 := by
  obtain ⟨ho, hden⟩ := dense_ne hθ.1 h0
  obtain ⟨p, hp⟩ := hden.nonempty
  obtain ⟨q, hq1, hq2, -⟩ := GlobalTheory.exists_mem_four_of_open_dense ho hden (Homeomorph.refl _)
    (Homeomorph.subLeft (-p)) (Homeomorph.refl _) (Homeomorph.refl _)
  have hs₀ := isTheta_tri a hθ p q
  have hne : tri θ p q 0 ≠ 0 := by
    rw [tri_zero]
    exact mul_ne_zero (mul_ne_zero hp hq1) hq2
  set s₀ := tri θ p q with hs₀def
  obtain ⟨p', q', hpq⟩ : ∃ p' q', (-(fderiv ℂ s₀ 0 v) / s₀ 0) * tri θ p' q' 0 + fderiv ℂ (tri θ p' q') 0 v ≠ 0 := by
    by_contra hall
    push_neg at hall
    exact hv (separates a hθ h0 _ v hall)
  have hs := isTheta_tri a hθ p' q'
  refine ⟨s₀, fun w => s₀ 0 * tri θ p' q' w - tri θ p' q' 0 * s₀ w, hs₀, IsTheta.lin a hs hs₀ _ _, hne, by ring, ?_⟩
  have hD := (((hs.1 0).hasFDerivAt.const_mul (s₀ 0)).sub ((hs₀.1 0).hasFDerivAt.const_mul (tri θ p' q' 0))).fderiv
  have hD' : fderiv ℂ (fun w => s₀ 0 * tri θ p' q' w - tri θ p' q' 0 * s₀ w) 0 v =
      s₀ 0 * fderiv ℂ (tri θ p' q') 0 v - tri θ p' q' 0 * fderiv ℂ s₀ 0 v := by
    have e : (fun w => s₀ 0 * tri θ p' q' w - tri θ p' q' 0 * s₀ w) =
        (fun y => s₀ 0 * tri θ p' q' y) - fun y => tri θ p' q' 0 * s₀ y := rfl
    rw [e]
    have := congrArg (fun B => B v) hD
    simpa using this
  rw [hD']
  intro hz
  apply hpq
  field_simp
  linear_combination hz
end GlobalTheory.CompanionTheory.Ar.Sl.Jump
