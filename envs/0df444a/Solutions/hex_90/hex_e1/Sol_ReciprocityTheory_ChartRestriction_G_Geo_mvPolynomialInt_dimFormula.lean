-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.mvPolynomialInt_dimFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:33:10.943287+00:00
-- url     : https://prove2.me/submissions/65c9e317-b404-4104-afc6-db2f33a59ae4

import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppA
import Theorems.hex_7d.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_dim_quot_add_height
import Theorems.hex_73.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_finiteRingKrullDim_mvPolynomialInt_quot
import Theorems.hex_76.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_of_isMaximal_int
import Theorems.hex_30.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_isPrime_map_mk
import Theorems.hex_d9.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_int_isJacobsonRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution {σ : Type*} [Finite σ] (P Q : Ideal (MvPolynomial σ ℤ))
    [P.IsPrime] [Q.IsPrime] (h : P ≤ Q) :
    ringKrullDim (MvPolynomial σ ℤ ⧸ Q) + ((Q.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞) =
      ringKrullDim (MvPolynomial σ ℤ ⧸ P) := by

  haveI : IsJacobsonRing ℤ := int_isJacobsonRing
  haveI := DimF.finiteRingKrullDim_mvPolynomialInt_quot P
  haveI : (Q.map (Ideal.Quotient.mk P)).IsPrime := DimF.isPrime_map_mk h
  have key := DimF.dim_quot_add_height (A := MvPolynomial σ ℤ ⧸ P)
    (DimF.height_eq_of_isMaximal_int P) (Q.map (Ideal.Quotient.mk P))

  rw [← key, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE h)]
end ReciprocityTheory.ChartRestriction.G.Geo
