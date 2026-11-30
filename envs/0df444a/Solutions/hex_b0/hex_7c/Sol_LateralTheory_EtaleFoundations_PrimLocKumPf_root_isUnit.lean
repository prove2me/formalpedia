-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.PrimLocKumPf.root_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:40:36.564608+00:00
-- url     : https://prove2.me/submissions/263f3c22-4f51-48de-bbbe-8c1643863593

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Theorems.hex_e9.hex_31.Thm_LateralTheory_EtaleFoundations_PrimLocKumPf_root_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocKumPf
namespace LateralTheory.EtaleFoundations.PrimLocKumPf
theorem _root_.solution {A : Type} [CommRing A] (q : ℕ) [NeZero q] (u : Aˣ) :
    IsUnit (AdjoinRoot.root (kpol q (u : A))) := by
  have h : IsUnit (AdjoinRoot.root (kpol q (u : A)) ^ q) := by
    rw [root_pow]; exact u.isUnit.map _
  exact (isUnit_pow_iff (NeZero.ne q)).mp h
end LateralTheory.EtaleFoundations.PrimLocKumPf
