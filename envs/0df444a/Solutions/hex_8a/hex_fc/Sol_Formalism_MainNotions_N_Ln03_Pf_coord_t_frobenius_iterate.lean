-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.coord_t_frobenius_iterate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:59:43.379705+00:00
-- url     : https://prove2.me/submissions/ce6a86bf-5f37-4230-940e-17e27efa0b2c

import Definitions.hex_ff.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PrimitiveRootPowPrime
import Definitions.hex_cd.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CrystallineToDeRhamInjective
import Definitions.hex_6b.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfKapUnit
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Definitions.hex_03.hex_60.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvExp
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_64.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_FrobeniusCoeffSupportBddBelow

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct Formalism.MainNotions.N.Ln03
open Formalism.MainNotions.N.Ln03.Pf.ConvolutionAlt
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution {T : LocLat G Qp LL O} (C : Coord W (baseIdOf hR) T) (i : ZMod n) (x : C.V) :
    ∀ k : ℕ, C.t (i + (k : ZMod n)) ((latOf C).phiIt i k x) = (W.φD T)^[k] (C.t i x)
  | 0 => by
    show C.t (i + ((0 : ℕ) : ZMod n)) x = C.t i x
    rw [Nat.cast_zero, add_zero]
  | k + 1 => by
    have ih := solution C i x k
    have e : i + ((k + 1 : ℕ) : ZMod n) - 1 = i + (k : ZMod n) := by push_cast; ring
    show C.t (i + ((k + 1 : ℕ) : ZMod n)) ((latOf C).φ (i + ((k + 1 : ℕ) : ZMod n)) ((latOf C).phiIt i k x)) = _
    rw [t_φ, e, ih, Function.iterate_succ_apply']
end Formalism.MainNotions.N.Ln03.Pf
