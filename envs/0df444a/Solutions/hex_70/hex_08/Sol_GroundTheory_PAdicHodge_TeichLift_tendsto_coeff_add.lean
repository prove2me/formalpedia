-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.tendsto_coeff_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:51.120945+00:00
-- url     : https://prove2.me/submissions/61dbb835-a353-48fa-9254-2790341e7c0a

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Theorems.hex_32.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_exists_holder_lt
import Theorems.hex_77.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_mono
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one
import Theorems.hex_ea.hex_d8.Thm_GroundTheory_PAdicHodge_TeichLift_exists_prefix_max
import Theorems.hex_ae.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_add_sub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {ι : Type*} {l : Filter ι} (z : Γ) {w : ι → Γ} (n : ℕ)
    (hw : ∀ δ > 0, ∀ᶠ i in l, T.PrefixLe (w i) n δ) :
    Tendsto (fun i => T.coeff (z + w i) n) l (𝓝 (T.coeff z n)) := by
  obtain ⟨B0, hB0, -⟩ := T.exists_prefix_max z n
  set B : ℝ := ‖B0‖ + 1 with hBdef
  have hB : 0 < B := by positivity
  have hzB : T.PrefixLe z n B := hB0.mono (by rw [hBdef]; linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ0, hδB, hδ⟩ := exists_holder_lt hB (coeffHolderExp_pos_le_one (p := p) n).1 hε
  filter_upwards [hw δ hδ0] with i hi
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (T.norm_coeff_add_sub_le n hδ0.le hδB hzB hi n le_rfl) (hδ δ hδ0.le le_rfl)
end GroundTheory.PAdicHodge.TeichLift
