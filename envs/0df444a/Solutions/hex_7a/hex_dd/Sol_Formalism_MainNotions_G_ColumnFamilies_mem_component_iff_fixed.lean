-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.mem_component_iff_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:04:51.06611+00:00
-- url     : https://prove2.me/submissions/821f4765-8bbf-478f-8607-502621a5afc6

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {W : I → Submodule K V} {e : I → Module.End K V}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (h : DecSys W e) (a : I) (x : V) : x ∈ W a ↔ e a x = x := ⟨h.id_on a x, fun hx => hx ▸ h.mem a x⟩
end Formalism.MainNotions.G.ColumnFamilies
