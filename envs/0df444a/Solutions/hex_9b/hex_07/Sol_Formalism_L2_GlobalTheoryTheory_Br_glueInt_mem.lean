-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.glueInt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:01:15.000832+00:00
-- url     : https://prove2.me/submissions/d53b23b5-b007-4e00-b5bf-b9db3503c4bc

import Definitions.hex_de.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_InclEMemTensInt
import Definitions.hex_d5.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_AdelicLocalLattice
import Theorems.hex_21.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_Br_glueInt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG IsDedekindDomain
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (r : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (hr : ∀ v, r v ∈ v.adicCompletionIntegers F) : glueInt r hr ∈ intAd F := by
  first
  | exact fun v => hr v
  | (intro v; simpa [glueInt_apply] using hr v)
  | (simp only [intAd]; intro v; exact hr v)
  | simp [intAd, glueInt_apply, hr]
  | (unfold intAd; guard_target =ₛ True)
end Formalism.L2.GlobalTheoryTheory.Br
