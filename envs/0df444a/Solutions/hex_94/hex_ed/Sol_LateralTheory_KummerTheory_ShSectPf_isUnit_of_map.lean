-- Prove2me | solution 1 for LateralTheory.KummerTheory.ShSectPf.isUnit_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:35.839122+00:00
-- url     : https://prove2.me/submissions/25e9b5f6-308f-46ae-ad8f-292d39402d84

import Definitions.hex_f3.hex_d4.Def_Development_EtaleCohomology_KummerTheory_SecSHPf
import Definitions.hex_14.hex_61.Def_Development_EtaleCohomology_KummerTheory_ShSectPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial IsLocalRing CategoryTheory AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ShSectPf
namespace LateralTheory.KummerTheory.ShSectPf
theorem _root_.solution {A K : Type} [CommRing A] [IsLocalRing A] [Field K] (φ : A →+* K)
    (hφ : ∀ a ∈ maximalIdeal A, φ a = 0) {a : A} (h : IsUnit (φ a)) : IsUnit a := by
  by_contra ha
  have := hφ a ((mem_maximalIdeal a).2 ha)
  rw [this] at h; exact not_isUnit_zero h
end LateralTheory.KummerTheory.ShSectPf
