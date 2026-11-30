-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPf.LeafCoords_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:47:05.266284+00:00
-- url     : https://prove2.me/submissions/74ff6f9d-7b80-4d62-801b-e60fb339af84

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
import Theorems.hex_6d.hex_2e.Thm_LateralTheory_E_LeafCoordsPf_linIndep_of_span
import Theorems.hex_08.hex_ed.Thm_LateralTheory_E_LeafCoordsPf_ideal_fg
import Theorems.hex_a3.hex_4a.Thm_LateralTheory_E_LeafCoordsPf_spread
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise
namespace LateralTheory.E.LeafCoordsPf
theorem _root_.solution (hPt : LeafCoordsPoint) (hN : LeafNakH) : LeafCoords := by
  intro d e A B _ _ _ I hB hBI P hP hIP
  obtain ⟨h, hh, t, y, ht, hI, hΩ⟩ := hPt d e A B I hB hBI P hP hIP
  obtain ⟨u1, hu1, h1⟩ := hN B B P hP _ I (ideal_fg I _ _ hB hBI) h hh hI
  have := hB.isStandardSmooth
  obtain ⟨u2, hu2, h2⟩ := hN B Ω[B⁄A] P hP _ ⊤ Module.Finite.fg_top h hh hΩ
  have hu : u1 * u2 ∉ P := fun H => (hP.mem_or_mem H).elim hu1 hu2
  obtain ⟨g, hg, hIg, hsp⟩ := spread d e A B I P t y (u1 * u2) hu ht
    (by
      rintro _ ⟨x, hx, rfl⟩
      have : u1 * x ∈ Ideal.span (Set.range t) := h1 (Submodule.smul_mem_pointwise_smul x u1 I hx)
      have := Ideal.mul_mem_left _ u2 this
      simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using this)
    (by
      rintro _ ⟨x, -, rfl⟩
      have : u2 • x ∈ Submodule.span B (Set.range (dyt (A := A) y t)) :=
        h2 (Submodule.smul_mem_pointwise_smul x u2 ⊤ trivial)
      show (u1 * u2) • x ∈ _
      rw [mul_smul]
      exact Submodule.smul_mem _ u1 this)
  exact ⟨g, hg, t, y, hIg, linIndep_of_span (e + d) hB g _ (by simp) hsp, hsp⟩
end LateralTheory.E.LeafCoordsPf
