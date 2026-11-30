-- Prove2me | solution 1 for GlobalTheory.T.block_central_element_commutes_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:09:58.616404+00:00
-- url     : https://prove2.me/submissions/4d2f8321-5fed-4e2e-b71e-acce2586fbbd

import Mathlib
import Definitions.hex_0f.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockCentralElementCommutesLevi
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_ba.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockCentralElementCommutesLeviStatement
import Theorems.hex_d3.hex_a2.Thm_GlobalTheory_CompanionTheory_ZjCentral_leviEmb_zj_comm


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (t : kˣ) (j : Fin h), ∀ y ∈ GroundTheory.Automorphic.Parabolic.levi k N (Zl.JC.blockIdx d hd), leviEmb k (stdBlocks d hd) (Zl.JC.zj d t j) * y = y * leviEmb k (stdBlocks d hd) (Zl.JC.zj d t j) := by
  first | exact @GlobalTheory.CompanionTheory.ZjCentral.leviEmb_zj_comm | exact GlobalTheory.CompanionTheory.ZjCentral.leviEmb_zj_comm | (intros; apply GlobalTheory.CompanionTheory.ZjCentral.leviEmb_zj_comm <;> assumption)
end _root_.GlobalTheory.T
