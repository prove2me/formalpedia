-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.BaseC.baseC_hL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:32:39.484168+00:00
-- url     : https://prove2.me/submissions/b1c0c031-0d0f-4d3c-904d-3b7a0d0284ac

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCBase
import Definitions.hex_72.hex_0c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_HeckeLift0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N Formalism.L2
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
variable {H what₂}
variable (M : MtFam0 H what₂) (Qw : what₂.places.Pl → Finset (HeightOneSpectrum (𝓞 H.E))) (hR : HeckeLift0 M Qw)
variable (X : CoefIn what₂)
namespace Formalism.L2.Fam.NPC.BaseC
theorem _root_.solution (hS : SplitK M Qw hR X) : (baseC M Qw hR X hS).hL = hLC M Qw hR := rfl
end Formalism.L2.Fam.NPC.BaseC
