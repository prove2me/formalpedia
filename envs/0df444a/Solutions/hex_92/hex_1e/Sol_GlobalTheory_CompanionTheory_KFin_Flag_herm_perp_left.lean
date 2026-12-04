-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.herm_perp_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:10:38.373708+00:00
-- url     : https://prove2.me/submissions/c3b505cd-58d3-469a-8cef-e4eed942c3a8

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_90.hex_86.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_smul_left
import Theorems.hex_85.hex_14.Thm_GlobalTheory_CompanionTheory_KFin_Flag_herm_sub_left
import Theorems.hex_be.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_herm_smul_left
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_6d.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_sub_left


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
    h (projV H x y w) z = h w z := by
  have := (mem_perp H).1 hz
  rw [projV_apply, herm_sub_left H, herm_sub_left H, herm_smul_left H, herm_smul_left H,
    this.1, this.2]
  ring
end GlobalTheory.CompanionTheory.KFin.Flag
