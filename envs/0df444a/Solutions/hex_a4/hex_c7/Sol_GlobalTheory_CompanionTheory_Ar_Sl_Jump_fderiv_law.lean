-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.Jump.fderiv_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:22:24.962218+00:00
-- url     : https://prove2.me/submissions/60569561-716c-4a5f-b00b-bc3e425851ed

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_38.hex_11.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LevelThreeSeparatesTangents
import Definitions.hex_c9.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaDerivativeBound
import Theorems.hex_3c.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_herm_add_left
import Theorems.hex_f7.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_herm_smul_left
import Theorems.hex_a4.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_Sl_Jump_IsTheta_mul
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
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
theorem _root_.solution {θ : (Fin g → ℂ) → ℂ} (h : a.IsTheta 1 θ) (l : a.u.Λ) (p c : Fin g → ℂ) :
    fderiv ℂ θ (p + l) c * θ p = θ (p + l) * (Real.pi * a.herm c l * θ p + fderiv ℂ θ p c) := by
  obtain ⟨hd, hl⟩ := h
  let A₀ : (Fin g → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun w => a.herm w l
      map_add' := fun x y => herm_add_left a x y l
      map_smul' := fun t x => by simpa using herm_smul_left a t x l }
  let A : (Fin g → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap A₀
  have hA : ∀ w, A w = a.herm w l := fun w => rfl
  have h1 : HasFDerivAt (fun v => θ (v + l)) (fderiv ℂ θ (p + l)) p :=
    (hasFDerivAt_comp_add_right (l : Fin g → ℂ)).2 (hd _).hasFDerivAt
  have h2 := ((((A.hasFDerivAt (x := p)).const_mul (Real.pi : ℂ)).add_const
    ((Real.pi : ℂ) / 2 * a.herm l l)).cexp.const_mul (a.χ l)).mul (hd p).hasFDerivAt
  have h3 : (fun v => θ (v + l)) = fun v => a.χ l * Complex.exp (Real.pi * A v + Real.pi / 2 * a.herm l l) * θ v := by
    funext v
    rw [hl l v, pow_one, hA]
  rw [h3] at h1
  have h4 := congrArg (fun B => B c) (h1.unique h2)
  have h5 : θ (p + l) = a.χ l * Complex.exp (Real.pi * A p + Real.pi / 2 * a.herm l l) * θ p := congrFun h3 p
  rw [h4, h5]
  simp [hA]
  ring
end GlobalTheory.CompanionTheory.Ar.Sl.Jump
