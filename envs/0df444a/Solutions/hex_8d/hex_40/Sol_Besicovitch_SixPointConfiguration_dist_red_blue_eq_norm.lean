-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.dist_red_blue_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:48.100006+00:00
-- url     : https://prove2.me/submissions/fda91909-9e45-422c-ad18-c32859e3ed7e

module
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E]
open Besicovitch.SixPointConfiguration
namespace Besicovitch.SixPointConfiguration
theorem _root_.solution (configuration : SixPointConfiguration E)
    (redLabel blueLabel : SixPointLabel) :
    dist (configuration .red redLabel) (configuration .blue blueLabel) =
      ‖configuration.rootDisplacement - configuration.redDisplacement redLabel -
        configuration.bluePullback blueLabel‖ := by
  simp only [rootDisplacement, redDisplacement, bluePullback, dist_eq_norm]
  rw [show
    (configuration .blue .root - configuration .red .root) -
        (configuration .red redLabel - configuration .red .root) -
          (configuration .blue .root - configuration .blue blueLabel) =
      configuration .blue blueLabel - configuration .red redLabel by abel]
  exact norm_sub_rev _ _
end Besicovitch.SixPointConfiguration
