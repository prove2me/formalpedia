-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.evalZero_X_eq_pi0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:46:43.49586+00:00
-- url     : https://prove2.me/submissions/9696ecdd-3090-44ab-9a7d-d7ba103c24a0

import Mathlib
import Definitions.hex_ba.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_PhiExp
import Definitions.hex_82.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_DvdOfDvdImage
import Definitions.hex_70.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FrobeniusUniformizerPowDvd
import Definitions.hex_cc.hex_f6.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_HasSubstPi0Series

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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) :
    Formalism.MainNotions.RamifiedCoefficientChains.Sh.at0 W PowerSeries.X = W.π₀ := by
  funext i
  exact PowerSeries.subst_X (hasSubst_pi0_series W hR)
end Formalism.MainNotions.N.Pv.LocalLengthBound
