-- Prove2me | solution 1 for GlobalTheory.SBFormInv.fullRk_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T03:59:29.091478+00:00
-- url     : https://prove2.me/submissions/d79f7bf4-83dd-4d4d-9a31-665554ea403c

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_3c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantFormZeroStatement
import Definitions.hex_4c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantFormFullRankBruhatVanishesStatement
import Definitions.hex_1a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LactMemFullRk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
open GlobalTheory GlobalTheory.SBFormInv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.SBFormInv
theorem _root_.solution {n d : ℕ} : fullRk k n d ≤ SB (Matrix (Fin n) (Fin d) k) := fun _ h => h.1
end GlobalTheory.SBFormInv
