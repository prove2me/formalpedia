-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_cuspWeight_eq_4817c4f5b205
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:52:28.582133+00:00
-- url     : https://prove2.me/submissions/d9ee0a6b-0398-4bbd-9eaf-2e86202abba5

import Mathlib
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_07.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_logRatio_torusSmul_52f819c3aa16
import Theorems.hex_28.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_descend_proj_1e63a0bdd083
import Theorems.hex_b3.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_ref_deg_eq_d45e330d7934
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
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {d : ℕ}
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]
open Classical
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
theorem _root_.solution (X : ComponentSetting D O Lt) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y))
    (hzb : z ∉ D.Bd) (hY : X.M.proj z ∈ X.S.R.Yo) : X.Cd.cuspWeight z / 2 = uFn X (X.M.proj z) := by
  have hXo : z ∈ D.Xo ∩ mcPts (mCoordIdeal D.y) := ⟨⟨hz, hzb⟩, hz⟩
  have h1 := X.S'.ph_eq z hXo
  have h2 := X.S.ph_eq z hXo hY
  have h3 := descend_proj X.M (fun c hc z hz => logRatio_torusSmul (ref_deg_eq X) c hc hz.1) hz
  have hu : uFn X (X.M.proj z) = X.S'.B.ph (X.M.proj z) +
      descend X.M (logRatio X.S'.ref X.S.ref) (X.M.proj z) - X.S.R.ph (X.M.proj z) := by
    simp [uFn, Set.piecewise_eq_of_mem _ _ _ hY]
  rw [hu, h1, h2, h3]
  simp only [cuspCorr, logRatio, phMu]
  ring
end GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
