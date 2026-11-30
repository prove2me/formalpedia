-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.dep_of_free_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:46:21.647133+00:00
-- url     : https://prove2.me/submissions/27fd3c91-4b39-4485-88b3-678db36b7b0c

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_a5.hex_c9.Thm_GlobalTheory_SnMass_VolN_DepCoords_dep_mono
import Theorems.hex_86.hex_72.Thm_GlobalTheory_SnMass_VolN_DepCoords_dep_one
import Theorems.hex_6f.hex_7b.Thm_GlobalTheory_SnMass_VolN_DepCoords_dep_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open DepCoords
namespace GlobalTheory.SnMass.VolN
theorem _root_.solution (k r : ℕ) (x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (d : ℕ)
    (hx : x ∈ Nset k r) (hf : ∀ β : Bk r, degB r β < d → cM k r β (Matrix.of.symm x) = 0) :
    Dep k r d (x - 1) := by
  induction d with
  | zero => exact dep_mono (dep_one hx) (Nat.zero_le 1)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact dep_one hx
    · exact dep_step hx hpos (ih (fun β hβ => hf β (by omega))) hf
end GlobalTheory.SnMass.VolN
