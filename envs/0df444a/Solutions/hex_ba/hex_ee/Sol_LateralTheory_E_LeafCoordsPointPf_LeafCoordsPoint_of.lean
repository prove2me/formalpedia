-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointPf.LeafCoordsPoint_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:00:06.009424+00:00
-- url     : https://prove2.me/submissions/a41e763c-e828-49f4-94b5-526974b3b96b

import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
import Theorems.hex_f3.hex_93.Thm_LateralTheory_E_LeafCoordsPointPf_clear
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointPf
open LateralTheory.E.LeafCoordsPf
open scoped Pointwise
namespace LateralTheory.E.LeafCoordsPointPf
theorem _root_.solution (hLoc : LeafCoordsPointLoc) : LeafCoordsPoint := by
  intro d e A B _ _ _ I hB hBI P hP hIP
  obtain ⟨t, y, ht, hI, hΩ⟩ := hLoc d e A B I hB hBI P hP hIP
  obtain ⟨h1, hh1, h1I⟩ := clear P hP I _ (ideal_fg I _ _ hB hBI) hI
  have := hB.isStandardSmooth
  obtain ⟨h2, hh2, h2Ω⟩ := clear P hP ⊤ _ Module.Finite.fg_top (fun ω _ => hΩ ω)
  refine ⟨h1 * h2, fun H => (hP.mem_or_mem H).elim hh1 hh2, t, y, ht, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (h1 * h2) • x ∈ _
    rw [mul_comm, mul_smul]
    exact Submodule.smul_mem _ h2 (h1I x hx)
  · rintro _ ⟨x, -, rfl⟩
    show (h1 * h2) • x ∈ _
    rw [mul_smul]
    exact Submodule.smul_mem _ h1 (h2Ω x trivial)
end LateralTheory.E.LeafCoordsPointPf
