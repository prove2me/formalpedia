-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaDecomp.finrank_img
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:57:15.623806+00:00
-- url     : https://prove2.me/submissions/727d9af2-4cc7-40a4-9a3a-93a488b1fe26

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Theorems.hex_5e.hex_dd.Thm_GlobalTheory_CompanionTheory_IwaDecomp_img_eq_map_linEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module PositivityTheory.Rg.BcB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDecomp
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwaDecomp
theorem _root_.solution (g : GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) : finrank ℂ (img g W) = finrank ℂ W := by
  rw [img_eq_map_linEquiv]
  exact LinearEquiv.finrank_map_eq (linEquiv g) W
end GlobalTheory.CompanionTheory.IwaDecomp
