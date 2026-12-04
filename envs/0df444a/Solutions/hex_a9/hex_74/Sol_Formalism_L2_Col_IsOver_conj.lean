-- Prove2me | solution 1 for Formalism.L2.Col.IsOver.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:35:00.797814+00:00
-- url     : https://prove2.me/submissions/f8d2f41f-fdca-49ac-80b5-3d96fac95f10

import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Theorems.hex_ad.hex_a0.Thm_Formalism_L2_Col_rll_cO_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E)
include hc
namespace Formalism.L2.Col
namespace IsOver
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {P : Pl E} (h : IsOver v P) : IsOver v (conjPrime₂ P) := by
  unfold IsOver at h ⊢
  rw [h]
  ext a
  rw [Ideal.mem_comap, Ideal.mem_comap, mem_conjP, rll_cO_algebraMap hc]
end IsOver
end Formalism.L2.Col
