-- Prove2me | solution 1 for Besicovitch.endpointCertificateB_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:31.927336+00:00
-- url     : https://prove2.me/submissions/805f0956-ad38-445a-8a81-8bfdf95826a8

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_a6.hex_85.Thm_Besicovitch_endpointCertificateS_coordinates
attribute [local simp] Besicovitch.endpointCertificateS_coordinates

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution (c B : ℝ) :
    endpointCertificateB (endpointCertificateCoordinates c B) = B := by
  simp [endpointCertificateB, endpointCertificateCoordinates]
  ring
end Besicovitch
