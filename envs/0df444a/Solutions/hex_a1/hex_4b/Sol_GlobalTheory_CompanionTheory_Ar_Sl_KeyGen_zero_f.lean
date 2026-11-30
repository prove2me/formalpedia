-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.KeyGen.zero_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:04:22.85062+00:00
-- url     : https://prove2.me/submissions/54bce10f-a640-44ec-ba68-8b74fe3d1b32

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_d1.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EqZeroOfSmulEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
variable {R : Type} [CommRing R] {Y : Scheme.{0}}
variable {p : Y ⟶ Sp R} {M : LB Y}
namespace GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
theorem _root_.solution (i : M.ι) : LB.Sec.f (0 : SecMod p M) i = 0 := rfl
end GlobalTheory.CompanionTheory.Ar.Sl.KeyGen
