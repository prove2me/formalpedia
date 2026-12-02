-- Prove2me | solution 1 for Besicovitch.sStar_le_6934_div_10000_certified
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:21:05.143565+00:00
-- url     : https://prove2.me/submissions/15cfefc3-ebbe-4493-9561-bbe3e8313d12

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_cc.hex_3f.Thm_Besicovitch_sStar_mem_isolation_box

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : sStar ≤ 6934 / 10000 := by
  exact sStar_mem_isolation_box.2.le.trans (by norm_num)
end Besicovitch
