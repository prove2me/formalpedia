-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.phii_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:55:30.193513+00:00
-- url     : https://prove2.me/submissions/e9151940-8f55-4f5f-ac82-e69dab22073a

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
import Theorems.hex_82.hex_79.Thm_Formalism_MainNotions_LiftingTheory_phii_step
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key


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
variable {O : Type} [CommRing O]
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (p : ℕ) (hp : p.Prime) [IsHausdorff (Ideal.span {((p : ℕ) : O)}) O]
    (φ : PowerSeries O →ₐ[O] PowerSeries O) (hφ : φ PowerSeries.X = (1 + PowerSeries.X) ^ p - 1)
    (a : Fin p → PowerSeries O) (h : ∑ k : Fin p, PowerSeries.X ^ (k : ℕ) * φ (a k) = 0) :
    ∀ k, a k = 0 := by
  have key : ∀ (m : ℕ) (a : Fin p → PowerSeries O),
      ∑ k : Fin p, PowerSeries.X ^ (k : ℕ) * φ (a k) = 0 → ∀ k, PowerSeries.coeff m (a k) = 0 := by
    intro m
    induction m with
    | zero =>
      intro a h k
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (phii_step p hp φ hφ a h).1 k
    | succ m ih =>
      intro a h k
      have := ih _ (phii_step p hp φ hφ a h).2 k
      rwa [PowerSeries.coeff_mk] at this
  intro k
  ext m
  rw [map_zero]
  exact key m a h k
end Formalism.MainNotions.LiftingTheory
