-- Prove2me | solution 1 for GlobalTheory.GeoTie.norm_sum_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T03:13:10.139227+00:00
-- url     : https://prove2.me/submissions/b0c6d727-afff-441a-b352-1571e07fbfcd

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_c0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormEqOfMemClosure
import Definitions.hex_b4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValCCuspOfSmul
import Definitions.hex_6d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupLatticeRationalFormMemLocalUnitBallStatement
import Definitions.hex_61.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneTmulMemSupLatticeOfMemLocalUnitBallStatement
import Definitions.hex_91.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightVectorRealizationExistsStatement
import Definitions.hex_3a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBasisRationalFormsLocalUnitBallStatement
import Definitions.hex_00.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitBallFiniteUnramifiedDescentComplexPadicStatement
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteUnramifiedApproximationPadicStatement
import Definitions.hex_09.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniformiserNormGapPadicEmbeddingStatement
import Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisTer
import Definitions.hex_3c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSumLeOfLe
import Theorems.hex_76.hex_c3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_UnramifiedExtensions_norm_sum_le_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {p : ℕ} [Fact p.Prime] {ι : Type} (s : Finset ι) (g : ι → ℂ_[p]) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k ∈ s, ‖g k‖ ≤ r) : ‖∑ k ∈ s, g k‖ ≤ r := by
  exact _root_.IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr h
