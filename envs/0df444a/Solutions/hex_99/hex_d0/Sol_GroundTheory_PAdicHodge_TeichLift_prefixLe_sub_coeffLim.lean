-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.prefixLe_sub_coeffLim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:59:34.100837+00:00
-- url     : https://prove2.me/submissions/a6a64e89-a2a4-4fda-8b11-c054a5c94c8f

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Theorems.hex_43.hex_ff.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub_of_coeff_near
import Theorems.hex_32.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_exists_holder_lt
import Theorems.hex_13.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_coeff_coeffLim
import Theorems.hex_77.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_mono
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one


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
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : ℕ → Γ} (h : ∀ m, CauchySeq fun k => T.coeff (x k) m)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, T.PrefixLe (x k - T.coeffLim x) n ε := by
  set y := T.coeffLim x
  set B := 1 + ∑ m ∈ Finset.range (n + 1), ‖T.coeff y m‖ with hBdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]; linarith [Finset.sum_nonneg fun m (_ : m ∈ Finset.range (n + 1)) =>
      norm_nonneg (T.coeff y m)]
  have hB : 0 < B := by linarith
  have hyB : ∀ m ≤ n, ‖T.coeff y m‖ + 1 ≤ B := fun m hm => by
    rw [hBdef, add_comm]
    exact add_le_add_right (Finset.single_le_sum (f := fun m => ‖T.coeff y m‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))) 1
  obtain ⟨δ, hδ0, hδB, hδ⟩ := exists_holder_lt hB (coeffHolderExp_pos_le_one (p := p) n).1 hε
  set δ1 := min δ 1 with hδ1
  have hδ10 : 0 < δ1 := lt_min hδ0 one_pos
  have hev : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (n + 1), ‖T.coeff (x k) m - T.coeff y m‖ < δ1 := by
    rw [Filter.eventually_all_finset]
    intro m _
    have := (T.tendsto_coeff_coeffLim h m)
    rw [Metric.tendsto_nhds] at this
    filter_upwards [this δ1 hδ10] with k hk
    rwa [dist_eq_norm] at hk
  filter_upwards [hev] with k hk
  have hk' : ∀ m ≤ n, ‖T.coeff (x k) m - T.coeff y m‖ ≤ δ1 := fun m hm =>
    (hk m (Finset.mem_range.2 (by omega))).le
  have hxB : T.PrefixLe (x k) n B := fun m hm => by
    have h1 : ‖T.coeff (x k) m‖ ≤ ‖T.coeff (x k) m - T.coeff y m‖ + ‖T.coeff y m‖ := by
      calc ‖T.coeff (x k) m‖ = ‖(T.coeff (x k) m - T.coeff y m) + T.coeff y m‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h2 := hk' m hm
    have h3 := hyB m hm
    have h4 : δ1 ≤ 1 := min_le_right _ _
    linarith
  have hyB' : T.PrefixLe y n B := fun m hm => by linarith [hyB m hm]
  have hδ1B : δ1 ≤ B := (min_le_right _ _).trans hB1
  have := T.prefixLe_sub_of_coeff_near n hδ10.le hδ1B hyB' hxB hk'
  exact this.mono (hδ δ1 hδ10.le (min_le_left _ _)).le
end GroundTheory.PAdicHodge.TeichLift
