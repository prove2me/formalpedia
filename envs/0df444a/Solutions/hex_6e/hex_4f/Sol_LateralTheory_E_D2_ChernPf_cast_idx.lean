-- Prove2me | solution 1 for LateralTheory.E.D2.ChernPf.cast_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:16.494129+00:00
-- url     : https://prove2.me/submissions/c3ed9baa-e5b8-463d-8168-89f5931b868f

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_1c.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafChernPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.ChernPf
variable {q : ℕ} {E : Spc} {N : ℕ}
namespace LateralTheory.E.D2.ChernPf
theorem _root_.solution {n i : Fin N → ℤ} (a : ∀ j, Ht q E (n j) (i j)) (j j' : Fin N) (e : j = j')
    (h1 : n j = n j') (h2 : i j = i j') : (a j).cast h1 h2 = a j' := by
  subst e; rfl
end LateralTheory.E.D2.ChernPf
