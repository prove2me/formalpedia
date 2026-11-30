-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.le_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:51:15.19995+00:00
-- url     : https://prove2.me/submissions/62b2e9cc-dfdb-4a70-8176-19f50b3c7c21

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
import Theorems.hex_9c.hex_5d.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_bdd_env

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z]
variable {S : Set (Z → ℂ)} {B : ℕ → ℝ}
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution (hB : ∀ N, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B N) {j : ℕ} {u : Z → ℂ} (hu : u ∈ S) {z : Z}
    (hz : j = 0 ∨ (2 : ℝ) ^ j ≤ 2 * ‖z‖) : ‖u z‖ ≤ cf S j :=
  le_csSup (bdd_env hB j) (Set.mem_insert_of_mem _ ⟨u, hu, z, hz, rfl⟩)
end PositivityTheory.Rg.Rsw.L.LWMaj
