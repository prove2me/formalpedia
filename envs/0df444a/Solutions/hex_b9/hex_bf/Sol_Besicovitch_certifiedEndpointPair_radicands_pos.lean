-- Prove2me | solution 1 for Besicovitch.certifiedEndpointPair_radicands_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:59.877231+00:00
-- url     : https://prove2.me/submissions/d118a86b-55ff-4113-9420-646d991f96e6

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_47.hex_4c.Thm_Besicovitch_certifiedEndpointPair_isEndpointPair
public import Theorems.hex_05.hex_05.Thm_Besicovitch_IsEndpointPair_radicands_pos


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    0 < (certifiedEndpointPair.2 ^ 2 - 1) / 2 ∧
      0 < (certifiedEndpointPair.2 ^ 2 +
        (4 * certifiedEndpointPair.1 ^ 2 - 2 * certifiedEndpointPair.1 -
          certifiedEndpointPair.2) ^ 2) / 2 - certifiedEndpointPair.1 ^ 2 :=
  certifiedEndpointPair_isEndpointPair.radicands_pos
end Besicovitch
