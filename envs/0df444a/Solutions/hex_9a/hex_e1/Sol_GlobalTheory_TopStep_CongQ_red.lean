-- Prove2me | solution 1 for GlobalTheory.TopStep.CongQ.red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:25:52.412018+00:00
-- url     : https://prove2.me/submissions/c2d6a315-f6eb-47b5-9a0d-29f78766c63d

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
import Theorems.hex_39.hex_6b.Thm_GlobalTheory_TopStep_redP_eq_zero_of_div
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_TopStep_reduction_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
omit [StarRing E]
namespace GlobalTheory.TopStep
namespace CongQ
theorem _root_.solution {a b : E} (h : CongQ P a b) : redP P a = redP P b := by
  have := redP_eq_zero_of_div h.2.2
  rwa [reduction_sub h.1 h.2.1, sub_eq_zero] at this
end CongQ
end GlobalTheory.TopStep
