-- Prove2me | solution 1 for Besicovitch.half_lt_sStar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:15:29.215185+00:00
-- url     : https://prove2.me/submissions/a5e83ef2-be63-4127-90d6-df3693c5c465

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_16.hex_2d.Thm_Besicovitch_half_lt_sStar_and_sStar_lt_one_certified

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 1 / 2 < sStar :=
  half_lt_sStar_and_sStar_lt_one_certified.1
end Besicovitch
