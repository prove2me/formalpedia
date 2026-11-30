-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.FirstChernUniqueness.sec_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:22.397536+00:00
-- url     : https://prove2.me/submissions/bb58962e-6c1e-4080-9b2e-c5d2a2291d17

import Definitions.hex_7b.hex_f4.Def_Development_EtaleCohomology_TateTwists_FirstChernSpecOfRepresentative
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FirstChernUniqueness
namespace LateralTheory.EtaleFoundations.FirstChernUniqueness
theorem _root_.solution {q : ℕ} {F : Shv (ZMod q)} (hF : IsZero F) (U : Scheme.{0}) (a b : Sec F U) : a = b := by
  have h1 : IsZero F.obj := (sheafToPresheaf _ _).map_isZero hF
  have h2 : IsZero (F.obj.obj (op U)) := h1.obj (op U)
  have := (ModuleCat.isZero_iff_subsingleton.mp h2)
  exact Subsingleton.elim _ _
end LateralTheory.EtaleFoundations.FirstChernUniqueness
