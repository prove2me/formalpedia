-- Prove2me | solution 1 for Besicovitch.existsUnique_endpointCertificate_fixedPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:55.336409+00:00
-- url     : https://prove2.me/submissions/3169224f-8b45-44ae-95f3-297099ce5fe4

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_e2.hex_8f.Thm_Besicovitch_endpointCertificateMap_contracting
public import Theorems.hex_93.hex_a4.Thm_Besicovitch_existsUnique_fixedPoint_mem


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    ∃! x, x ∈ endpointCertificateBox ∧ IsFixedPt endpointCertificateMap x := by
  refine existsUnique_fixedPoint_mem (K := (1 / 10 ^ 9 : ℝ≥0))
    ⟨0, by simp [endpointCertificateBox]⟩
    Metric.isClosed_closedBall.isComplete endpointCertificateMap_mapsTo ?_
  simpa only using endpointCertificateMap_contracting
end Besicovitch
