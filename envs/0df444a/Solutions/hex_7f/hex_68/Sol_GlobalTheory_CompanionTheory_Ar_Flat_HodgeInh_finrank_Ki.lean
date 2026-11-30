-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh.finrank_Ki
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:14.751901+00:00
-- url     : https://prove2.me/submissions/a9c9cd03-6c8e-4d6c-b26a-d83e52576196

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
open HodgeDeterminantLattice
attribute [local instance] cyc
attribute [local instance] cm
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
theorem _root_.solution : Module.finrank ℚ Ki = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) Ki (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
  decide
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeInh
