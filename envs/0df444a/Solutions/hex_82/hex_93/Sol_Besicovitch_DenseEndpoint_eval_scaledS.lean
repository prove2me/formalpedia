-- Prove2me | solution 1 for Besicovitch.DenseEndpoint.eval_scaledS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:17.825674+00:00
-- url     : https://prove2.me/submissions/0b63e1f6-3703-4d85-9c99-315b1a896243

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_bd.hex_df.Thm_Besicovitch_DenseBivariatePolynomial_eval_add
public import Theorems.hex_1f.hex_fd.Thm_Besicovitch_DenseBivariatePolynomial_eval_constant
public import Theorems.hex_64.hex_5a.Thm_Besicovitch_DenseBivariatePolynomial_eval_first
public import Theorems.hex_5e.hex_06.Thm_Besicovitch_DenseBivariatePolynomial_eval_scale
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
public import Theorems.hex_55.hex_61.Thm_Besicovitch_DenseUnivariate_eval_scale


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
namespace DenseEndpoint
theorem _root_.solution (u : EndpointCertificateSpace) :
    DenseBivariatePolynomial.eval DenseEndpoint.scaledS (u 0) (u 1) =
      endpointCertificateS u := by
  simp [DenseEndpoint.scaledS, endpointCertificateS, DenseBivariatePolynomial.eval_add,
    DenseBivariatePolynomial.eval_scale, DenseBivariatePolynomial.eval_constant,
    DenseBivariatePolynomial.eval_first]
end DenseEndpoint
end Besicovitch
