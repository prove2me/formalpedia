-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.locF_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:34:09.742744+00:00
-- url     : https://prove2.me/submissions/7d06d16d-6751-4b33-b426-c152a517aa0e

import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_96.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_LinkRing
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
variable {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
variable {W : LocWach PD LL O v n}
variable {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O} {T : LocLat G Qp LL O} {c : ZMod n}
  {hΔ : DeltaRho hR uZ ιZ c} {ell : ℕ}
variable (Lb : LevB W) (C : Coord W (baseIdOf hR) T)
namespace Formalism.MainNotions.N.Ln03
theorem _root_.solution (κ : PowerSeries O) (s : ℕ) {x y : C.V} (hx : x ∈ (latOf C).N c)
    (hy : y ∈ (latOf C).N c) (h : x = y) : locF Lb C κ s x hx = locF Lb C κ s y hy := by
  subst h
  rfl
end Formalism.MainNotions.N.Ln03
