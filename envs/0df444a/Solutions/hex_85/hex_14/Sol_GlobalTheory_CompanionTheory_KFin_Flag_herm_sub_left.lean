-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.herm_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:54:15.445479+00:00
-- url     : https://prove2.me/submissions/b043d81a-3c7b-4451-ad3f-d7a29950cbc9

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_65.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Flag
theorem _root_.solution (H : IsHerm c h) (x y z : V) : h (x - y) z = h x z - h y z := by
  rw [H.symm z (x - y), herm_sub_right H, map_sub, ← H.symm, ← H.symm]
end GlobalTheory.CompanionTheory.KFin.Flag
