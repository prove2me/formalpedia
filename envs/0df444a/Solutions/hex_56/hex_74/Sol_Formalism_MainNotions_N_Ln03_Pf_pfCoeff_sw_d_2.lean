-- Prove2me | solution 2 for Formalism.MainNotions.N.Ln03.Pf.pfCoeff_sw_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:42.225238+00:00
-- url     : https://prove2.me/submissions/44fe065a-1afa-469e-a14e-c4bc0f3edb9f

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
theorem solution (hR : Ring9 W) (i : ZMod n) (a : PowerSeries O) :
    pfCoeff_sw i ((baseIdOf hR).d a) = (baseIdOf hR).d a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
