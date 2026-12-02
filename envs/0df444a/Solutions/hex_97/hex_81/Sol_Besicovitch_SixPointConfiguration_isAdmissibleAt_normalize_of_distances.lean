-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.isAdmissibleAt_normalize_of_distances
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:40.543711+00:00
-- url     : https://prove2.me/submissions/21e358d7-4c1d-4967-b8e0-87e3e37e86e9

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_61.hex_de.Def_Besicovitch_SixPoint_Normalization
public import Theorems.hex_bd.hex_2b.Thm_Besicovitch_SixPointConfiguration_dist_normalize

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution (configuration : SixPointConfiguration E)
    (origin : E) {scale d γ q s : ℝ} (hscale : 0 < scale)
    (hroot : dist (configuration .red .root) (configuration .blue .root) = scale)
    (hchild : ∀ color label, label ≠ .root →
      dist (configuration color .root) (configuration color label) ≤ d)
    (hsibling : ∀ color,
      2 * γ * d < dist (configuration color .left) (configuration color .right))
    (hq : q = d / scale) (hq_le_one : q ≤ 1) (hs_le : s ≤ γ * q) :
    (configuration.normalize origin scale).IsAdmissibleAt s := by
  constructor
  · rw [configuration.dist_normalize origin hscale, hroot]
    exact div_self hscale.ne'
  · intro color label hlabel
    rw [configuration.dist_normalize origin hscale]
    calc
      _ ≤ d / scale := div_le_div_of_nonneg_right (hchild color label hlabel) hscale.le
      _ = q := hq.symm
      _ ≤ 1 := hq_le_one
  · intro color
    rw [configuration.dist_normalize origin hscale]
    have hscaled : 2 * γ * (d / scale) <
        dist (configuration color .left) (configuration color .right) / scale := by
      calc
        _ = (2 * γ * d) / scale := by ring
        _ < _ := (div_lt_div_iff_of_pos_right hscale).2 (hsibling color)
    rw [← hq] at hscaled
    nlinarith
end Besicovitch.SixPointConfiguration
