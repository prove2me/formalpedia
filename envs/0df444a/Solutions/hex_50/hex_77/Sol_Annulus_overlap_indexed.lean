-- Prove2me | solution 1 for Annulus.overlap_indexed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:29.759458+00:00
-- url     : https://prove2.me/submissions/96ef413b-9f61-4621-a848-2278b186c982

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_0c.hex_3e.Thm_Annulus_pieceFam_equalWidth
public import Theorems.hex_a1.hex_4a.Thm_Annulus_holeF_pieceFam_subset
public import Theorems.hex_41.hex_5c.Thm_Annulus_volume_holeF_le_pieceFam
public import Theorems.hex_75.hex_9d.Thm_Annulus_excessF_pieceFam_le
public import Theorems.hex_20.hex_60.Thm_Annulus_ang_pieceFam
public import Theorems.hex_b4.hex_78.Thm_Annulus_exists_angle_bound
public import Theorems.hex_13.hex_dd.Thm_Annulus_cEq_pos
public import Theorems.hex_f5.hex_08.Thm_Annulus_equalWidth_overlap
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ kRho / 2000)
    (hH : holeF P ⊆ closedBall 0 r) :
    ENNReal.ofReal (cEq / r) * volume (holeF P) ≤ excessF P := by
  obtain ⟨θ, hθ, hθP⟩ := exists_angle_bound P
  set N : ℝ := (Fintype.card ι : ℝ)
  have hc : 0 < cEq / r := div_pos cEq_pos hr
  have hA : (0 : ℝ) < kA := by norm_num [kA]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set w : ℝ := min (r / 100) (min (kRho * θ / kA) (ε / (2 * (N + 1) * (1 + cEq / r))))
  have hw : 0 < w := lt_min (by positivity) (lt_min (div_pos (mul_pos kRho_pos hθ) hA)
    (div_pos (by exact_mod_cast hε) (by positivity)))
  have hwr : w ≤ r / 100 := min_le_left _ _
  have hwθ : w ≤ kRho * θ / kA := (min_le_right _ _).trans (min_le_left _ _)
  have hwε : w ≤ ε / (2 * (N + 1) * (1 + cEq / r)) := (min_le_right _ _).trans (min_le_right _ _)
  have hsep : AngleSep (pieceFam P hw) w := by
    intro p q hpq
    rw [ang_pieceFam] at hpq ⊢
    have := hθP _ _ hpq
    rw [le_div_iff₀ hA] at hwθ
    nlinarith [kRho_pos]
  have hmain := equalWidth_overlap (pieceFam P hw) hw (pieceFam_equalWidth P hw) hr hrρ hwr hsep
    ((holeF_pieceFam_subset P hw).trans hH)
  have h1 := volume_holeF_le_pieceFam P hw
  have h2 := excessF_pieceFam_le P hw
  calc ENNReal.ofReal (cEq / r) * volume (holeF P)
      ≤ ENNReal.ofReal (cEq / r) * (volume (holeF (pieceFam P hw)) +
          ENNReal.ofReal (N * (2 * w))) := by gcongr
    _ = ENNReal.ofReal (cEq / r) * volume (holeF (pieceFam P hw)) +
          ENNReal.ofReal (cEq / r * (N * (2 * w))) := by
        rw [mul_add, ENNReal.ofReal_mul hc.le]
    _ ≤ excessF P + ENNReal.ofReal (N * (2 * w)) + ENNReal.ofReal (cEq / r * (N * (2 * w))) := by
        gcongr; exact hmain.trans h2
    _ = excessF P + ENNReal.ofReal ((1 + cEq / r) * (N * (2 * w))) := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ ≤ excessF P + ε := by
        gcongr
        rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
        rw [le_div_iff₀ (by positivity)] at hwε
        have hN : 0 ≤ N := by positivity
        nlinarith
end Annulus
