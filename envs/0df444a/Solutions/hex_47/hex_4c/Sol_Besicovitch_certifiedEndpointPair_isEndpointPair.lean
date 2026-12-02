-- Prove2me | solution 1 for Besicovitch.certifiedEndpointPair_isEndpointPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:07.779951+00:00
-- url     : https://prove2.me/submissions/14bd3f4e-9da4-41ad-92f5-524428f519bb

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_ad.hex_df.Thm_Besicovitch_certifiedEndpointPair_isEndpointPolynomialPair
public import Theorems.hex_62.hex_5c.Thm_Besicovitch_isEndpointPair_of_isEndpointPolynomialPair


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    IsEndpointPair certifiedEndpointPair.1 certifiedEndpointPair.2 :=
  isEndpointPair_of_isEndpointPolynomialPair certifiedEndpointPair_isEndpointPolynomialPair
end Besicovitch
