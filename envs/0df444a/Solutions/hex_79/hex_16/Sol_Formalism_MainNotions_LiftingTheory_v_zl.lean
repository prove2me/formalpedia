-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.v_zl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:17:10.264838+00:00
-- url     : https://prove2.me/submissions/189c1988-be09-45c8-bbfe-fb95bec16d00

import Mathlib
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Definitions.hex_b1.hex_d1.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharp
import Definitions.hex_bf.hex_ea.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddUnitInvHolds
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Definitions.hex_3b.hex_37.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpOddG
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_f0.hex_b8.Def_Formalism_GaussValuationBounds_GaussValueContraction_ScaledPowMemSpanCeil
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Theorems.hex_ac.hex_f3.Thm_Formalism_MainNotions_LiftingTheory_zl_v_unit
import Theorems.hex_c3.hex_67.Thm_Formalism_MainNotions_LiftingTheory_zl_v_pow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {H : LocHW l P}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (LL : FinExt l) (z : ℤ_[l]) (hz : z ≠ 0) :
    P.v LL (algebraMap ℤ_[l] ↥LL.1 z) = ((z.valuation : ℕ) : WithTop ℚ) := by
  have hs := PadicInt.unitCoeff_spec hz
  have h1 : algebraMap ℤ_[l] ↥LL.1 z =
      algebraMap ↥(OL LL) ↥LL.1
        ((Units.map (algebraMap ℤ_[l] ↥(OL LL)).toMonoidHom (PadicInt.unitCoeff hz) : (↥(OL LL))ˣ) :
          ↥(OL LL)) * ((l : ℕ) : ↥LL.1) ^ z.valuation := by
    conv_lhs => rw [hs]
    rw [map_mul, map_pow, map_natCast]
    rfl
  rw [h1, AddValuation.map_mul, zl_v_unit, zl_v_pow, zero_add]
end Formalism.MainNotions.LiftingTheory
