-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.gammaA_natCast_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:24:13.420315+00:00
-- url     : https://prove2.me/submissions/248c5607-b20e-42bf-9dff-8f794f95b67a

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_01.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusMemPullbackOfInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.LiftingTheory Formalism.MainNotions.CrystallineLiftingInputs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh
theorem _root_.solution (W : LocWach PD LL O v n) (g : W.Gam) (N : ℕ) :
    W.γA g (((PD.p : ℕ) : LetA O n) ^ N) = ((PD.p : ℕ) : LetA O n) ^ N := by
  rw [map_pow, map_natCast]
end Formalism.MainNotions.RamifiedCoefficientChains.Sh
