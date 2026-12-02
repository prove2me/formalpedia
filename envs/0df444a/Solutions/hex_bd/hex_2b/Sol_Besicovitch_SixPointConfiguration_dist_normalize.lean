-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.dist_normalize
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:51:34.1384+00:00
-- url     : https://prove2.me/submissions/73da3a4e-e107-4914-af3e-5025c37e3e5c

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_61.hex_de.Def_Besicovitch_SixPoint_Normalization

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution (configuration : SixPointConfiguration E)
    (origin : E) {scale : ℝ}
    (hscale : 0 < scale) (color₁ color₂ : SixPointColor) (label₁ label₂ : SixPointLabel) :
    dist (configuration.normalize origin scale color₁ label₁)
        (configuration.normalize origin scale color₂ label₂) =
      dist (configuration color₁ label₁) (configuration color₂ label₂) / scale := by
  simp [normalize, dist_smul₀, Real.norm_eq_abs, abs_of_pos hscale, div_eq_inv_mul]
end Besicovitch.SixPointConfiguration
