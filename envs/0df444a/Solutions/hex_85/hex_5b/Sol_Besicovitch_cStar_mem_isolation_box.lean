-- Prove2me | solution 1 for Besicovitch.cStar_mem_isolation_box
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:51.42066+00:00
-- url     : https://prove2.me/submissions/ec8ec002-53e7-4f5c-a69e-6f2cfe3bfaff

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_47.hex_4c.Thm_Besicovitch_certifiedEndpointPair_isEndpointPair
public import Theorems.hex_52.hex_11.Thm_Besicovitch_cStar_eq_certifiedEndpointPair_fst
public import Theorems.hex_d3.hex_2f.Thm_Besicovitch_IsEndpointPair_c_mem_isolation_box


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    13866128436518096 / 10 ^ 16 < cStar ∧
      cStar < 13866128436518100 / 10 ^ 16 := by
  rw [cStar_eq_certifiedEndpointPair_fst]
  exact certifiedEndpointPair_isEndpointPair.c_mem_isolation_box
end Besicovitch
