-- Prove2me | solution 1 for Besicovitch.endpointCertificateMap_eq_update
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:58.599759+00:00
-- url     : https://prove2.me/submissions/e2eb6311-96cf-4368-afa3-1c7514723a61

module
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
public import Definitions.hex_2e.hex_c6.Def_Besicovitch_Certificates_DensePolynomial
public import Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
public import Definitions.hex_68.hex_95.Def_Besicovitch_Certificates_EndpointIsolation
public import Theorems.hex_bd.hex_df.Thm_Besicovitch_DenseBivariatePolynomial_eval_add
public import Theorems.hex_64.hex_5a.Thm_Besicovitch_DenseBivariatePolynomial_eval_first
public import Theorems.hex_ef.hex_6c.Thm_Besicovitch_DenseBivariatePolynomial_eval_neg
public import Theorems.hex_5e.hex_06.Thm_Besicovitch_DenseBivariatePolynomial_eval_scale
public import Theorems.hex_b0.hex_e8.Thm_Besicovitch_DenseBivariatePolynomial_eval_second
public import Theorems.hex_da.hex_37.Thm_Besicovitch_DenseUnivariate_eval_add
public import Theorems.hex_37.hex_d3.Thm_Besicovitch_DenseUnivariate_eval_neg
public import Theorems.hex_55.hex_61.Thm_Besicovitch_DenseUnivariate_eval_scale


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Function NNReal Set
open Besicovitch
namespace Besicovitch
theorem _root_.solution (x : EndpointCertificateSpace) :
    endpointCertificateMap x =
      x - endpointCertificatePreconditioner (endpointCertificateSystem x) := by
  funext i
  fin_cases i <;>
    simp [endpointCertificateMap, endpointCertificateSystem, endpointCertificatePreconditioner,
      DenseEndpoint.fixedMap, DenseBivariatePolynomial.eval_add,
      DenseBivariatePolynomial.eval_neg, DenseBivariatePolynomial.eval_scale,
      DenseBivariatePolynomial.eval_first, DenseBivariatePolynomial.eval_second] <;> ring
end Besicovitch
