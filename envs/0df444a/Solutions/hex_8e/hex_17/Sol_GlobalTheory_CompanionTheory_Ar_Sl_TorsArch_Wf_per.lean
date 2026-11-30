-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.Wf_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:28:06.391058+00:00
-- url     : https://prove2.me/submissions/499057f1-077e-47a7-a685-c0f00cb76380

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_4b.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_pt_add_lat
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_fi_ne
import Theorems.hex_35.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_norm_fi
import Theorems.hex_35.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_Wf_eq
import Theorems.hex_03.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_herm_nsmul_re
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_ea.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_exists_chart_5599c818fd08
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {P : RigLB G} {z : Sp ℂ ⟶ S} {g : ℕ}
  (a : ArchFrame P z g)
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
theorem _root_.solution (t : GenN P N) (ht : t.IsGen) {l : Fin g → ℂ} (hl : l ∈ a.u.Λ) (v : Fin g → ℂ) :
    ‖Wf a t (v + l)‖ = ‖Wf a t v‖ := by
  obtain ⟨i, hi⟩ := exists_chart (P := P) (a.pt (N • v))
  obtain ⟨j, hj⟩ := exists_chart (P := P) (a.pt v)
  have hNl : N • l ∈ a.u.Λ := a.u.Λ.toAddSubmonoid.nsmul_mem hl N
  have hp : a.pt (v + l) = a.pt v := pt_add_lat a v hl
  have hnv : N • (v + l) = N • v + N • l := smul_add _ _ _
  have hpN : a.pt (N • (v + l)) = a.pt (N • v) := by rw [hnv, pt_add_lat a _ hNl]
  have hi' : a.pt (N • (v + l)) c0 ∈ P.L.U i := by rw [hpN]; exact hi
  have hj' : a.pt (v + l) c0 ∈ P.L.U j := by rw [hp]; exact hj
  rw [Wf_eq a t ht hi' hj', Wf_eq a t ht hi hj]
  have n1 := norm_fi a hj ⟨l, hl⟩
  have n2 := norm_fi a hi ⟨N • l, hNl⟩
  simp only [] at n1 n2
  rw [← hnv, herm_nsmul_re, herm_nsmul_re] at n2
  have hexp : Real.exp (Real.pi * ((N : ℝ) ^ 2 * (a.herm v l).re) +
      Real.pi / 2 * ((N : ℝ) ^ 2 * (a.herm l l).re)) =
      Real.exp (Real.pi * (a.herm v l).re + Real.pi / 2 * (a.herm l l).re) ^ (N ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hexp] at n2
  have hF : ‖fi a i (N • (v + l))‖ ≠ 0 := norm_ne_zero_iff.2 (fi_ne a hi')
  have he := (Real.exp_pos (Real.pi * (a.herm v l).re + Real.pi / 2 * (a.herm l l).re)).ne'
  simp only [R, norm_div, norm_mul, norm_pow]
  rw [hp, n1, n2, mul_pow]
  field_simp
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
