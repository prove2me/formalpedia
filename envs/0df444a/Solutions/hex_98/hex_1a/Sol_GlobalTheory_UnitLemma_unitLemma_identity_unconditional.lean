-- Prove2me | solution 1 for GlobalTheory.UnitLemma.unitLemma_identity_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:05:26.828129+00:00
-- url     : https://prove2.me/submissions/dd2ef71a-96aa-435c-8cfa-7771e6cf906b

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_70.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnitaryGroupEveryResidueOfLieStatement
import Definitions.hex_a6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaLieAlgebraUnitaryGroupOfJacquetRallisStatement
import Definitions.hex_af.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisUnitMatchAllRanksStatement
import Definitions.hex_79.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLemmaUnramifiedProductUnitaryGroups
import Theorems.hex_7f.hex_85.Thm_GlobalTheory_T_jacquetRallisUnitMatch_all_ranks
import Theorems.hex_77.hex_c7.Thm_GlobalTheory_T_unitLemma_lieAlgebra_unitaryGroup_of_jacquetRallis
import Theorems.hex_7a.hex_30.Thm_GlobalTheory_T_unitLemma_unitary_group_every_residue_of_lie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma
namespace GlobalTheory.UnitLemma
theorem _root_.solution :
    ∀ (K : UQ) (B₁ B₂ : InvAlg K), B₁.g * B₁.σ B₁.g = 1 → B₂.g * B₂.σ B₂.g = 1 →
      (B₁.P * B₂.P).Separable → InvAlg.Identity B₁ B₂ :=
  GlobalTheory.T.unitLemma_unitary_group_every_residue_of_lie (GlobalTheory.T.unitLemma_lieAlgebra_unitaryGroup_of_jacquetRallis GlobalTheory.T.jacquetRallisUnitMatch_all_ranks).1
end GlobalTheory.UnitLemma
