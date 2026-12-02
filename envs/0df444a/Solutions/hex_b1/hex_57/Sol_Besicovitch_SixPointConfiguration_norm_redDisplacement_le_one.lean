-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.norm_redDisplacement_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:44.446323+00:00
-- url     : https://prove2.me/submissions/f6a9300f-80b7-46f7-97a3-ee1993aaf548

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
theorem _root_.solution {configuration : SixPointConfiguration E} {s : ℝ}
    (h : configuration.IsAdmissibleAt s) {label : SixPointLabel} (hlabel : label ≠ .root) :
    ‖configuration.redDisplacement label‖ ≤ 1 := by
  rw [redDisplacement, norm_sub_rev]
  simpa [dist_eq_norm] using h.child_distance .red label hlabel
end Besicovitch.SixPointConfiguration
