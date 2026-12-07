-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.WMaj.uu_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:55.200401+00:00
-- url     : https://prove2.me/submissions/7f613007-57e5-42b5-b22b-60e6e4a450be

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_bd.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBound
import Theorems.hex_54.hex_af.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_al_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2 GlobalTheory.CompanionTheory.DInt2.WMaj
namespace GlobalTheory.CompanionTheory.DInt2.WMaj
theorem _root_.solution (h : M22) (hΔ : 0 < (Matrix.of h).det) : 0 < uu h := by
  have : 0 < ‖al h‖ := norm_pos_iff.mpr (al_ne h hΔ)
  unfold uu
  positivity
end GlobalTheory.CompanionTheory.DInt2.WMaj
