-- Prove2me | solution 1 for GlobalTheory.TopStep.extI_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:46.286405+00:00
-- url     : https://prove2.me/submissions/4d6fe2be-4f09-4c7f-b004-031528fb32ca

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E : Type} [Field E] {N n : ℕ} (hN : N = n + 1)
variable [NumberField E] [StarRing E]
variable {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.TopStep
theorem _root_.solution (j : GLint E n P) : (extI hN P j).1 = sumE hN j.1 1 := rfl
end GlobalTheory.TopStep
