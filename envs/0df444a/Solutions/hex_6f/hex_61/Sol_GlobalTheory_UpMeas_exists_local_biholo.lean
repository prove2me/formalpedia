-- Prove2me | solution 1 for GlobalTheory.UpMeas.exists_local_biholo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:38:43.227318+00:00
-- url     : https://prove2.me/submissions/ae635f0d-91c3-4925-a33f-bb5ebb3ae3e6

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_7a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetInterPreimage
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_ef.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedImmersionChartInjectiveDerivative
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_67.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryIntegralOffStrata
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_14.hex_7c.Thm_GlobalTheory_Vert_Flag_Adjacent_symm
import Theorems.hex_df.hex_81.Thm_GlobalTheory_Vert_Flag_SameStep_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.UpMeas
open Set Filter Topology MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.TruncCoord GlobalTheory.RegToResolution
open scoped ENNReal
namespace GlobalTheory.UpMeas
theorem _root_.solution {d : ℕ} {θ : (Fin d → ℂ) → Fin d → ℂ} {a : Fin d → ℂ} (hθ : AnalyticAt ℂ θ a)
    (J : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) (hJ : fderiv ℂ θ a = J) :
    ∃ Θ : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ), ⇑Θ = θ ∧ a ∈ Θ.source ∧ AnalyticOnNhd ℂ Θ Θ.source ∧
      AnalyticOnNhd ℂ Θ.symm Θ.target := by
  have hs : HasStrictFDerivAt θ (J : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) a := hJ ▸ hθ.hasStrictFDerivAt
  let Θ₀ := hs.toOpenPartialHomeomorph θ
  have ha : a ∈ Θ₀.source := hs.mem_toOpenPartialHomeomorph_source
  have hsymm : AnalyticAt ℂ Θ₀.symm (Θ₀ a) := Θ₀.analyticAt_symm' ha hθ hJ
  have hO : IsOpen ({x | AnalyticAt ℂ θ x} ∩ (Θ₀.source ∩ Θ₀ ⁻¹' {w | AnalyticAt ℂ Θ₀.symm w})) :=
    (isOpen_analyticAt ℂ θ).inter (Θ₀.isOpen_inter_preimage (isOpen_analyticAt ℂ _))
  refine ⟨Θ₀.restrOpen _ hO, rfl, ⟨ha, hθ, ha, hsymm⟩, fun x hx => hx.2.1, fun w hw => ?_⟩
  have h := hw.2.2.2
  rw [mem_preimage, mem_setOf_eq] at h
  change AnalyticAt ℂ Θ₀.symm (Θ₀ (Θ₀.symm w)) at h
  rwa [Θ₀.right_inv hw.1] at h
end GlobalTheory.UpMeas
