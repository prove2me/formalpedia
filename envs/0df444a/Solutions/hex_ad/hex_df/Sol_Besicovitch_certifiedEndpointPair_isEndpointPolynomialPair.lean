-- Prove2me | solution 1 for Besicovitch.certifiedEndpointPair_isEndpointPolynomialPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:30.046913+00:00
-- url     : https://prove2.me/submissions/b7e135b1-3e2d-4f35-a18c-07c05f69f3b7

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_e3.hex_41.Thm_Besicovitch_existsUnique_isEndpointPolynomialPair


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    IsEndpointPolynomialPair certifiedEndpointPair.1 certifiedEndpointPair.2 :=
  Classical.choose_spec existsUnique_isEndpointPolynomialPair.exists
end Besicovitch
