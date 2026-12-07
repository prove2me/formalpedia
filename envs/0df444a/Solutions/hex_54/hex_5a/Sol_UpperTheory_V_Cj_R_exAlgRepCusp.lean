-- Prove2me | solution 1 for UpperTheory.V.Cj.R.exAlgRepCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:32:17.642076+00:00
-- url     : https://prove2.me/submissions/11ebc0b0-8be3-4f68-85c5-8a49e0663a2e

import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_MapInfChar
import Definitions.hex_d0.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_ExistsAlgRepQdetEqSmulOneOfIsReg
import Definitions.hex_0f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_WindowLinearEntryEstimate
import Definitions.hex_b1.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_WindowIntegerGapBound
import Definitions.hex_a6.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylAlgebraQuantumDet_ExistsScalar
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_27.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_ExAlgRepCusp
import Theorems.hex_d2.hex_97.Thm_UpperTheory_V_Cj_R_exAlgRep
import Theorems.hex_1c.hex_c0.Thm_GlobalTheory_CuspRep_ParLaws_hasInfChar_infChar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.WeylC UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Cj UpperTheory.V.Cj.R
namespace UpperTheory.V.Cj.R
theorem _root_.solution : ExAlgRepCusp := by
  intro E _ _ _ a π hπ
  have h := fun τ => ParLaws.hasInfChar_infChar (CG.mk π) τ
  obtain ⟨Ξ, hΞ⟩ := exAlgRep E a (CG.mk π).infChar fun τ => ⟨(h τ).1, hπ τ⟩
  exact ⟨Ξ, fun τ => ⟨_, h τ, hΞ τ⟩⟩
end UpperTheory.V.Cj.R
