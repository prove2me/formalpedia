-- Prove2me | solution 1 for DynSetCover.corollary_6_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:17:28.080934+00:00
-- url     : https://prove2.me/submissions/32c0d907-e44d-4889-80f7-d5c50e08edae
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_08.hex_c1.Def_DynSetCover_Potential
import Theorems.hex_03.hex_cb.Thm_DynSetCover_proposition_6_1
import Theorems.hex_22.hex_34.Thm_DynSetCover_proposition_6_7

section
namespace DynSetCover

theorem chk_corollary_6_8 (inst : Instance) (N : ℕ) (hN : 2 ≤ N) (ce : Fin inst.u → Fin inst.m)
    (hce : inst.IsCheapest ce) (s : State inst) (hs : IsBoundary inst N ce s) :
    (s.active.Nonempty →
      inst.cost0 (physCover inst s) ≤
        1024 * (1 + Real.log (inst.maxLoad s.active : ℝ)) * inst.OPT0 s.active) ∧
    (s.active = ∅ → s.copies = ∅ ∧ physCover inst s = ∅) := by
  have h67 := DynSetCover.proposition_6_7 inst N hN ce hce s hs
  have h61 := DynSetCover.proposition_6_1 inst N hN ce hce s hs 512 (fun i => (h67 i).2.2)
  refine ⟨fun hA => ?_, fun hA => ?_⟩
  · have := h61.1 hA
    linarith
  · have hc := h61.2 hA
    exact ⟨hc, by simp [physCover, hc]⟩

end DynSetCover
end

theorem solution : type_of% @DynSetCover.chk_corollary_6_8 := @DynSetCover.chk_corollary_6_8
