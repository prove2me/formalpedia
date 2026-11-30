-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.src_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:56:24.493128+00:00
-- url     : https://prove2.me/submissions/7e8f8832-c380-44ec-8694-e175189d17d6

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Theorems.hex_39.hex_68.Thm_Formalism_MainNotions_Pf14_colSpan_mul_unit
import Theorems.hex_5a.hex_39.Thm_Formalism_MainNotions_Pf14_matQ_inv
import Theorems.hex_d4.hex_8b.Thm_Formalism_MainNotions_Pf14_Ng_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
variable {p n' : ℕ} [Fact p.Prime] {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (φ : WF p n' ≃+* W) (g : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g)
    (h : Matrix (Fin k) (Fin k) Qq) :
    colSpan W (h * ((matQ φ g)⁻¹).transpose) = colSpan W h := by
  rw [matQ_inv φ g hg]
  exact colSpan_mul_unit h (Ng φ g) (Ngi φ g) (Ng_unit φ g hg)
end Formalism.MainNotions.Pf14
