-- Prove2me | solution 1 for GroundTheory.Global.reduceIsogeny_mulIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:03:07.241119+00:00
-- url     : https://prove2.me/submissions/eb82380e-0a31-4b3f-840c-3729523a1952

import Mathlib
import Definitions.hex_1d.hex_2a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonconstant
import Definitions.hex_bb.hex_00.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogenyMap
import Theorems.hex_03.hex_13.Thm_GroundTheory_Global_reduceFF_zsmul_genericPoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
variable [W.IsElliptic] [W'.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (n : ℤ) (hn : n ≠ 0) :
    reduceIsogeny K W W (mulIsogeny (W.baseChange K) n hn) = mulIsogeny (W.map (residue 𝒪)) n hn :=
  Subtype.ext (reduceFF_zsmul_genericPoint K W n)
end GroundTheory.Global
