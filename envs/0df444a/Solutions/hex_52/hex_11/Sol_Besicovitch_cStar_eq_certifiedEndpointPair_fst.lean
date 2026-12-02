-- Prove2me | solution 1 for Besicovitch.cStar_eq_certifiedEndpointPair_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:16.662167+00:00
-- url     : https://prove2.me/submissions/830ec62f-4a20-465d-ba36-67cc01bc6a38

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_47.hex_4c.Thm_Besicovitch_certifiedEndpointPair_isEndpointPair
public import Theorems.hex_7d.hex_88.Thm_Besicovitch_IsEndpointPolynomialPair_eq_certifiedEndpointPair
public import Theorems.hex_10.hex_12.Thm_Besicovitch_IsEndpointPair_eq_certifiedEndpointPair
public import Theorems.hex_e6.hex_e2.Thm_Besicovitch_cStar_eq_of_isEndpointPair_of_unique


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : cStar = certifiedEndpointPair.1 := by
  apply cStar_eq_of_isEndpointPair_of_unique certifiedEndpointPair_isEndpointPair
  intro c B h
  exact congrArg Prod.fst h.eq_certifiedEndpointPair
end Besicovitch
