-- Prove2me | solution 1 for GlobalTheory.SmoothForms.envRep_envOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:43.296562+00:00
-- url     : https://prove2.me/submissions/558daf91-28d9-4ac0-b00e-a39b4f762e3d

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_cb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpDataStatement
import Definitions.hex_b6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKindStatement
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutingAlgebrasFiniteSpanStatement
import Definitions.hex_d8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRepStatement
import Definitions.hex_fb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEnvelopingAlgHomUnitaryLieAlgebraStatement
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EnvelopingMapSurjectiveStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlacesStatement
import Definitions.hex_09.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPowStatement
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeightStatement
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProofStatement
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFiniteCosetsAdelicUnitaryBoundedDenominatoStatement
import Definitions.hex_9f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBoundStatement
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalAnisotropicFrameBoundedCMStatement
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ShortLatticeVectorBoundedSizeOfOrthogonalFrameStatement
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AnisotropicFiniteLengthsOfShortLatticeVectorStatement
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalFrameOfAnisotropicFiniteLengthsStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Theorems.hex_e4.hex_49.Thm_P2M_GlobalTheory_SmoothForms_envRep___ea5a4c88b041
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.SmoothForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ} {V : HSp D}
namespace GlobalTheory.SmoothForms
theorem _root_.solution (R : RealPoints θ V) (τ : D.what₂.Tau) (w : List (LieAt V τ) →₀ ℂ) :
    envRep R τ (envOf V τ w) = w.sum fun l c => c • ((l.map (atPlace V τ)).map (opInf R)).prod := by
  rw [envOf, map_finsuppSum]
  refine Finsupp.sum_congr fun l _ => ?_
  rw [map_smul, map_list_prod, List.map_map, List.map_map]
  congr 2
  exact List.map_congr_left fun X _ => envRep_ι R τ X
end GlobalTheory.SmoothForms
