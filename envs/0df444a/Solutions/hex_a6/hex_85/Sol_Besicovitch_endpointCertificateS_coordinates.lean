-- Prove2me | solution 1 for Besicovitch.endpointCertificateS_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:45.954684+00:00
-- url     : https://prove2.me/submissions/39fa7338-2ff2-48ee-81ff-963bace32695

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution (c B : ℝ) :
    endpointCertificateS (endpointCertificateCoordinates c B) = c / 2 := by
  simp [endpointCertificateS, endpointCertificateCoordinates]
end Besicovitch
