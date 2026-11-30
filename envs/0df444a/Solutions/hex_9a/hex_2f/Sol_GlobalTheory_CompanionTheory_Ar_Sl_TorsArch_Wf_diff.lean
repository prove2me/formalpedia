-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsArch.Wf_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:28:03.52546+00:00
-- url     : https://prove2.me/submissions/df1f03af-cd82-40a1-9907-d156efd89271

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_61.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TorsionValueNormEqThetaNorm
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_fi_ne
import Theorems.hex_06.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_mem_wc
import Theorems.hex_35.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_Wf_eq
import Theorems.hex_d7.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_isOpen_chart
import Theorems.hex_7e.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_diffAt_val
import Theorems.hex_05.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsArch_diffAt_fi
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution (t : GenN P N) (ht : t.IsGen) : Differentiable ℂ (Wf a t) := by
  intro v₀
  obtain ⟨i, hi⟩ := exists_chart (P := P) (a.pt (N • v₀))
  obtain ⟨j, hj⟩ := exists_chart (P := P) (a.pt v₀)
  have hc := mem_wc a hi hj
  have d1 := diffAt_val a _ (t.s ![i, j]).val hc
  have d2 := diffAt_fi a hj
  have hsm : DifferentiableAt ℂ (fun v : Fin g → ℂ => N • v) v₀ := differentiableAt_id.const_smul N
  have d3 : DifferentiableAt ℂ (fun v => fi a i (N • v)) v₀ :=
    DifferentiableAt.comp v₀ (diffAt_fi a hi) hsm
  have d : DifferentiableAt ℂ (R a t i j) v₀ := by
    show DifferentiableAt ℂ (fun v => R a t i j v) v₀
    simp only [R, div_eq_mul_inv]
    exact (d1.fun_mul (d2.fun_pow (N ^ 2))).fun_mul (d3.fun_inv (fi_ne a hi))
  refine d.congr_of_eventuallyEq ?_
  have o1 : IsOpen {v : Fin g → ℂ | a.pt (N • v) c0 ∈ P.L.U i} :=
    (isOpen_chart a (P.L.U i)).preimage (continuous_const_smul N)
  filter_upwards [o1.mem_nhds hi, (isOpen_chart a _).mem_nhds hj] with v h1 h2
  exact Wf_eq a t ht h1 h2
end GlobalTheory.CompanionTheory.Ar.Sl.TorsArch
