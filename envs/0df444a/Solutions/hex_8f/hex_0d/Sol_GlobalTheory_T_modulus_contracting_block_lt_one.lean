-- Prove2me | solution 1 for GlobalTheory.T.modulus_contracting_block_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:34.901903+00:00
-- url     : https://prove2.me/submissions/ea8f5379-afb8-4250-bd10-b05e257677ea

import Mathlib
import Definitions.hex_e9.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusContractingBlockLtOne
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_62.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusContractingBlockLtOneStatement
import Theorems.hex_65.hex_ad.Thm_GlobalTheory_CompanionTheory_JCModulus_modulus_zj_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N), (∀ a, 0 < d a) → ∀ (t : kˣ), ValuativeRel.valuation k (t : k) < 1 → ∀ (j : Fin h), j.val + 1 < h → modulus k (fun a => Fin (d a)) (Zl.JC.zj d t j) < 1 := by
  first | exact @GlobalTheory.CompanionTheory.JCModulus.modulus_zj_lt_one | exact GlobalTheory.CompanionTheory.JCModulus.modulus_zj_lt_one | (intros; apply GlobalTheory.CompanionTheory.JCModulus.modulus_zj_lt_one <;> assumption)
end _root_.GlobalTheory.T
