-- Prove2me | solution 2 for GlobalTheory.ThK.ThetaKV.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:17:45.235262+00:00
-- url     : https://prove2.me/submissions/1204934f-8d2f-46a0-8670-b25bbaccaa87

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterExponentListStatement
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMaximalCompactLocalConjStatement
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_37.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstOfPolConst
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitContinuousStatement
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_50.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalCharactersParabolicInductionStatement
import Definitions.hex_19.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansionStatement
import Definitions.hex_6a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactElementInStabilizerStatement
import Definitions.hex_27.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataExistsBlockSplitting
import Theorems.hex_fe.hex_f1.Thm_Formalism_DivisionValues_OperatorNormFrames_exists_section
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_92.hex_29.Thm_GlobalTheory_UnifUniq_exists_section
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ThetaKV
theorem _root_.solution {P V : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup V] [Module ℂ V]
    (S : Submodule ℂ P) (Z : P →ₗ[ℂ] V) (hon : S.map Z = ⊤) : ∃ s : V →ₗ[ℂ] P, ∀ u, s u ∈ S ∧ Z (s u) = u := by
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective (Z.comp S.subtype)
    (by rw [LinearMap.range_comp, Submodule.range_subtype, hon])
  refine ⟨S.subtype.comp g, fun u => ⟨(g u).2, ?_⟩⟩
  have := LinearMap.congr_fun hg u
  simpa using this
