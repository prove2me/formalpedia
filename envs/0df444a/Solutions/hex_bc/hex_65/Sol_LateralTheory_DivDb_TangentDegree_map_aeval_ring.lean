-- Prove2me | solution 1 for LateralTheory.DivDb.TangentDegree.map_aeval_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:54.165372+00:00
-- url     : https://prove2.me/submissions/1e33acbc-79ca-472f-88e0-eff72fd8abe8

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_0c.hex_5f.Def_Development_EtaleCohomology_DivisorCycles_TangentDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentDegree
open LateralTheory.DivDb
variable {C : Type} [Field C]
namespace LateralTheory.DivDb.TangentDegree
theorem _root_.solution {R S σ : Type} [CommRing R] [CommRing S] [Algebra C R] [Algebra C S] (k : R →+* S)
    (hk : k.comp (algebraMap C R) = algebraMap C S) (x : σ → R) (f : MvPolynomial σ C) :
    k (MvPolynomial.aeval x f) = MvPolynomial.aeval (k ∘ x) f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hk]
end LateralTheory.DivDb.TangentDegree
