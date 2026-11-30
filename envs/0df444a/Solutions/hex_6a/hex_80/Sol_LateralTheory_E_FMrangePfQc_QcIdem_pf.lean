-- Prove2me | solution 1 for LateralTheory.E.FMrangePfQc.QcIdem_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:34:25.697146+00:00
-- url     : https://prove2.me/submissions/07d1d867-8e2d-4fc1-80f1-57a9a0dfac1f

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_30.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePfQc
import Theorems.hex_e7.hex_d9.Thm_LateralTheory_E_FMrangePfQc_finset_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePfQc
namespace LateralTheory.E.FMrangePfQc
theorem _root_.solution : QcIdem := by
  intro W _ hW U hU
  obtain ⟨t, ht⟩ := (@PrimeSpectrum.isCompact_isOpen_iff W _ (U : Set (Spec (CommRingCat.of W)))).1 ⟨hU, U.isOpen⟩
  obtain ⟨e, he, hpe⟩ := finset_idem hW t
  refine ⟨e, he, fun p => ?_⟩
  rw [← hpe p, ht]
  rfl
end LateralTheory.E.FMrangePfQc
