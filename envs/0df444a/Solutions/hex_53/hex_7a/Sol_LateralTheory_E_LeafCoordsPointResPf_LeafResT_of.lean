-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.LeafResT_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:04:51.573371+00:00
-- url     : https://prove2.me/submissions/2d969d0d-1aef-4fde-a8e0-de9ced1034b4

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Theorems.hex_8c.hex_0b.Thm_LateralTheory_E_LeafCoordsPointResPf_pick
import Theorems.hex_6e.hex_67.Thm_LateralTheory_E_LeafCoordsPointResPf_span_one_tmul
import Theorems.hex_7d.hex_5b.Thm_GlobalTheory_SS_DefectZero_span_one_tmul
import Theorems.hex_08.hex_ed.Thm_LateralTheory_E_LeafCoordsPf_ideal_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution (hD : LeafResDimI) : LeafResT := by
  intro d e A B _ _ _ I hB hBI P _ hIP
  have hfg := ideal_fg I _ _ hB hBI
  have : Module.Finite B I := Module.Finite.iff_fg.mpr hfg
  obtain ⟨f, hf⟩ := pick d (fun m : I => (1 : P.ResidueField) ⊗ₜ[B] m) 0 (span_one_tmul P) (hD d e A B I hB hBI P hIP)
  exact ⟨f, hf⟩
end LateralTheory.E.LeafCoordsPointResPf
