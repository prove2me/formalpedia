-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_height_eq_of_isMaximal_of_finiteType_int_7db1a8c36fee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:42.374899+00:00
-- url     : https://prove2.me/submissions/10444ba4-3ab2-41ca-ad67-84c80872cfca

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsClosedPointGenericFibre
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Definitions.hex_11.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PClosedPointOfGenericFibre
import Theorems.hex_76.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_of_isMaximal_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain NumberField
open GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
namespace GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R]
    [Algebra.FiniteType ℤ R] (M N : Ideal R) (hM : M.IsMaximal) (hN : N.IsMaximal) :
    M.height = N.height := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType ℤ R›
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let e := (Ideal.quotientKerAlgEquivOfSurjective hf).toRingEquiv
  have hM' : (M.comap e).IsMaximal := Ideal.comap_isMaximal_of_surjective e e.surjective
  have hN' : (N.comap e).IsMaximal := Ideal.comap_isMaximal_of_surjective e e.surjective
  rw [← RingEquiv.height_comap e M, ← RingEquiv.height_comap e N]
  exact ReciprocityTheory.ChartRestriction.G.Geo.DimF.height_eq_of_isMaximal_int (RingHom.ker f) _ _ hM' hN'
end GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
