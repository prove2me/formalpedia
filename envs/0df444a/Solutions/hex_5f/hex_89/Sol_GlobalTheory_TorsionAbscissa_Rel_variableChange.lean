-- Prove2me | solution 1 for GlobalTheory.TorsionAbscissa.Rel.variableChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:35:35.660466+00:00
-- url     : https://prove2.me/submissions/2c67a73c-9581-4671-85af-2667d9c6b87e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionAbscissa
namespace GlobalTheory.TorsionAbscissa
namespace Rel
theorem _root_.solution {K : Type*} [CommRing K] {W : WeierstrassCurve K}
    (C : WeierstrassCurve.VariableChange K) {X₁ Z₁ X₂ Z₂ X₃ Z₃ X₄ Z₄ : K}
    (h : Rel W X₁ Z₁ X₂ Z₂ X₃ Z₃ X₄ Z₄) :
    ((C.u⁻¹ : Kˣ) ^ 2 * (X₃ - C.r * Z₃) * Z₄ + (C.u⁻¹ : Kˣ) ^ 2 * (X₄ - C.r * Z₄) * Z₃) *
        prodF (C • W) ((C.u⁻¹ : Kˣ) ^ 2 * (X₁ - C.r * Z₁)) Z₁ ((C.u⁻¹ : Kˣ) ^ 2 * (X₂ - C.r * Z₂)) Z₂ =
      (C.u⁻¹ : Kˣ) ^ 2 * (X₃ - C.r * Z₃) * ((C.u⁻¹ : Kˣ) ^ 2 * (X₄ - C.r * Z₄)) *
        sumF (C • W) ((C.u⁻¹ : Kˣ) ^ 2 * (X₁ - C.r * Z₁)) Z₁ ((C.u⁻¹ : Kˣ) ^ 2 * (X₂ - C.r * Z₂)) Z₂ := by
  obtain ⟨h1, h2, h3⟩ := h
  have hp : prodF (C • W) ((C.u⁻¹ : Kˣ) ^ 2 * (X₁ - C.r * Z₁)) Z₁ ((C.u⁻¹ : Kˣ) ^ 2 * (X₂ - C.r * Z₂)) Z₂ =
      ((C.u⁻¹ : Kˣ) : K) ^ 8 * (prodF W X₁ Z₁ X₂ Z₂ - C.r * sumF W X₁ Z₁ X₂ Z₂ +
        C.r ^ 2 * (X₁ * Z₂ - X₂ * Z₁) ^ 2) := by
    simp only [prodF, sumF, WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      WeierstrassCurve.variableChange_b₈]
    ring
  have hs : sumF (C • W) ((C.u⁻¹ : Kˣ) ^ 2 * (X₁ - C.r * Z₁)) Z₁ ((C.u⁻¹ : Kˣ) ^ 2 * (X₂ - C.r * Z₂)) Z₂ =
      ((C.u⁻¹ : Kˣ) : K) ^ 6 * (sumF W X₁ Z₁ X₂ Z₂ - 2 * C.r * (X₁ * Z₂ - X₂ * Z₁) ^ 2) := by
    simp only [prodF, sumF, WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆,
      WeierstrassCurve.variableChange_b₂]
    ring
  rw [hp, hs]
  linear_combination ((C.u⁻¹ : Kˣ) : K) ^ 10 * (h1 - 2 * C.r * h2 + C.r ^ 2 * h3)
end Rel
end GlobalTheory.TorsionAbscissa
