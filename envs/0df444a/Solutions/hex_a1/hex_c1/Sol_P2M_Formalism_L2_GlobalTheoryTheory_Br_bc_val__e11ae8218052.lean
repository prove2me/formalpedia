-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_Br_bc_val__e11ae8218052
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:15.412284+00:00
-- url     : https://prove2.me/submissions/fb57def4-69e7-4a38-9ca3-2332cc7aae7e

import Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
import Definitions.hex_a8.hex_34.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapPropertiesOfSymmetricForms
import Definitions.hex_7b.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ColSpanMap
import Definitions.hex_97.hex_27.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClsCrdEqGlob
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map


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
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (g : GL (Fin n) A) :
    ((bc φ g : GL (Fin n) B) : Matrix (Fin n) (Fin n) B) = (g : Matrix (Fin n) (Fin n) A).map φ := rfl
end Formalism.L2.GlobalTheoryTheory.Br
