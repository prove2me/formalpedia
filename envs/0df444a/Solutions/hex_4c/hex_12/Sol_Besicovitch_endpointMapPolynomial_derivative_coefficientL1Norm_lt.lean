-- Prove2me | solution 1 for Besicovitch.endpointMapPolynomial_derivative_coefficientL1Norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:06:27.834141+00:00
-- url     : https://prove2.me/submissions/1f54df6f-12c8-42f3-bfbc-bea751bae169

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
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
namespace Besicovitch
theorem _root_.solution (i : Fin 2) :
    DenseBivariatePolynomial.coefficientL1Norm
        (DenseBivariatePolynomial.derivFirst (DenseEndpoint.fixedMap i)) +
      DenseBivariatePolynomial.coefficientL1Norm
        (DenseBivariatePolynomial.derivSecond (DenseEndpoint.fixedMap i)) <
      1 / 10 ^ 9 := by
  fin_cases i <;>
    norm_num [DenseBivariatePolynomial.coefficientL1Norm, DenseEndpoint.fixedMap,
      DenseEndpoint.balance, DenseEndpoint.gram, DenseEndpoint.scaledS, DenseEndpoint.scaledB,
      DenseBivariatePolynomial.add, DenseBivariatePolynomial.neg, DenseBivariatePolynomial.scale,
      DenseBivariatePolynomial.mul, DenseBivariatePolynomial.scaleRow, DenseBivariatePolynomial.pow,
      DenseBivariatePolynomial.constant, DenseBivariatePolynomial.first,
      DenseBivariatePolynomial.second, DenseBivariatePolynomial.derivFirst,
      DenseBivariatePolynomial.derivSecond, DenseUnivariate.add, DenseUnivariate.neg,
      DenseUnivariate.scale, DenseUnivariate.mul, DenseUnivariate.deriv,
      DenseUnivariate.coefficientL1Norm]
end Besicovitch
