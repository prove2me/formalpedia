-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.herm_perp_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:54:07.276638+00:00
-- url     : https://prove2.me/submissions/21468893-c4e8-44ee-8205-e00c90b41753

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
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
theorem _root_.solution (H : IsHerm c h) {x y z : V} (hz : z ∈ perp H x y) (w : V) :
    h z (projV H x y w) = h z w := by
  have := (mem_perp H).1 hz
  have h1 : h z x = 0 := by rw [H.symm x z, this.1, map_zero]
  have h2 : h z y = 0 := by rw [H.symm y z, this.2, map_zero]
  rw [projV_apply, herm_sub_right H, herm_sub_right H, H.smul_right, H.smul_right, h1, h2]
  ring
end GlobalTheory.CompanionTheory.KFin.Flag
