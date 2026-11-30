-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_uFn_bound_07ee314078e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:36:46.206619+00:00
-- url     : https://prove2.me/submissions/f98c7892-2049-4685-8dff-9e493d06174a

import Mathlib
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_07.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
import Theorems.hex_3a.hex_32.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_continuous_descend_29157d53c253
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
theorem _root_.solution (X : ComponentSetting D O Lt) :
    ∃ C C' : ℝ, ∀ x ∈ X.S.R.Yo, |uFn X x| ≤ C + C' * Real.log (X.S.R.r x) := by
  obtain ⟨CB, hCB⟩ := X.S'.B.bdd
  obtain ⟨CV, hCV⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_descend X.M X.S'.ref_smooth X.S.ref_smooth (ref_deg_eq X)).continuousOn
  refine ⟨CB + CV + |X.S.R.Cph|, |X.S.R.Clog|, fun x hx => ?_⟩
  have h1 := hCB x
  have h2 : |descend X.M (logRatio X.S'.ref X.S.ref) x| ≤ CV := by
    simpa [Real.norm_eq_abs] using hCV x (Set.mem_univ x)
  have hr : 0 ≤ Real.log (X.S.R.r x) := Real.log_nonneg (X.S.R.one_le_r x hx)
  have h3 := X.S.R.ph_le x hx
  have h4 : -(X.S.R.Clog * Real.log (X.S.R.r x)) ≤ X.S.R.ph x := by
    rw [← neg_mul]
    exact X.S.R.ph_ge x hx
  have h5 : X.S.R.Clog * Real.log (X.S.R.r x) ≤ |X.S.R.Clog| * Real.log (X.S.R.r x) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hr
  have h6 : 0 ≤ |X.S.R.Clog| * Real.log (X.S.R.r x) := mul_nonneg (abs_nonneg _) hr
  have h7 := le_abs_self X.S.R.Cph
  have h8 := abs_nonneg X.S.R.Cph
  have hu : uFn X x = X.S'.B.ph x + descend X.M (logRatio X.S'.ref X.S.ref) x - X.S.R.ph x := by
    simp [uFn, Set.piecewise_eq_of_mem _ _ _ hx]
  rw [hu]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
end GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
