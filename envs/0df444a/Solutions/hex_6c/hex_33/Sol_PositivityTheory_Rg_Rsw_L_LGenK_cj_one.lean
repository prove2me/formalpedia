-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.cj_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:39:03.473882+00:00
-- url     : https://prove2.me/submissions/7fc60f76-34ad-49b3-910c-b30cace9e4c6

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {R : Type} [CommRing R] (s : R →+* R)
omit [Fintype n]
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution : cj s (1 : Matrix n n R) = 1 := by
  ext i j; simp [cj, Matrix.one_apply]; split_ifs <;> simp_all [eq_comm]
end PositivityTheory.Rg.Rsw.L.LGenK
