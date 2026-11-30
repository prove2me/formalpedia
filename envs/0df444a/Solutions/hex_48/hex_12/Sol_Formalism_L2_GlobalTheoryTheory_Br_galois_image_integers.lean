-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.galois_image_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:14:11.262985+00:00
-- url     : https://prove2.me/submissions/d879f0ee-c986-45d5-90dd-aae7b11be5a4

import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
import Definitions.hex_9b.hex_10.Def_Formalism_LocalToGlobal_HermitianForms_PrkSmul
import Definitions.hex_2a.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FixOrthogonalVector
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open NumberField Formalism.UG Matrix
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (σ : E →+* E) (r : 𝓞 E) : σ (r : E) ∈ (algebraMap (𝓞 E) E).range :=
  ⟨⟨σ (r : E), (r.2).map σ.toIntAlgHom⟩, rfl⟩
end Formalism.L2.GlobalTheoryTheory.Br
