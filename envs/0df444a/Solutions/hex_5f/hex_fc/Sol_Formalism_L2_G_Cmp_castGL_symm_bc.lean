-- Prove2me | solution 1 for Formalism.L2.G.Cmp.castGL_symm_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:39:35.913387+00:00
-- url     : https://prove2.me/submissions/8444b434-aa79-496a-bffc-0c2d5d6d4c0d

import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
namespace Formalism.L2.G.Cmp
theorem _root_.solution {a b : ℕ} (h : a = b) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : GL (Fin b) R) :
    (castGL h S).symm (bc f g) = bc f ((castGL h R).symm g) := by
  subst h; rfl
end Formalism.L2.G.Cmp
