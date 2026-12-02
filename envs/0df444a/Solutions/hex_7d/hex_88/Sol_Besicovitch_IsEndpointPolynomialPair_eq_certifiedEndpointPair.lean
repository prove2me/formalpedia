-- Prove2me | solution 1 for Besicovitch.IsEndpointPolynomialPair.eq_certifiedEndpointPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:08.257525+00:00
-- url     : https://prove2.me/submissions/2c96fd85-9460-491b-8b8a-83840fddbdfc

module
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Theorems.hex_ad.hex_df.Thm_Besicovitch_certifiedEndpointPair_isEndpointPolynomialPair
public import Theorems.hex_e3.hex_41.Thm_Besicovitch_existsUnique_isEndpointPolynomialPair


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
namespace IsEndpointPolynomialPair
theorem _root_.solution {c B : ℝ}
    (h : IsEndpointPolynomialPair c B) : (c, B) = certifiedEndpointPair := by
  apply existsUnique_isEndpointPolynomialPair.unique
  · exact h
  · exact certifiedEndpointPair_isEndpointPolynomialPair
end IsEndpointPolynomialPair
end Besicovitch
