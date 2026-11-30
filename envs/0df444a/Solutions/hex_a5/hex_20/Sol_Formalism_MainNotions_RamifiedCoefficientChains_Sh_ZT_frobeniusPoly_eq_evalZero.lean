-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.frobeniusPoly_eq_evalZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:06:00.416235+00:00
-- url     : https://prove2.me/submissions/37203bd4-0e44-4c5b-a371-36f8a0842a12

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Theorems.hex_66.hex_da.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evaluation_add
import Theorems.hex_49.hex_68.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_mul
import Theorems.hex_8f.hex_75.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_X_eq_pi0
import Theorems.hex_ea.hex_ea.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_C
import Theorems.hex_44.hex_e5.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
theorem _root_.solution (hR9 : R9 W T) (X : ℕ) :
    fMX W 1 X = at0 W (PowerSeries.X * (PowerSeries.X + ((PD.p : ℕ) : PowerSeries O)) ^ X) := by
  rw [evalZero_mul W hR9.hz, evalZero_pow W hR9.hz, evaluation_add W hR9.hz, evalZero_X_eq_pi0 W hR9.hz, ← map_natCast PowerSeries.C, evalZero_C,
    map_natCast, Formalism.MainNotions.CrystallineLiftingInputs.fMX, pow_one]
  rfl
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
