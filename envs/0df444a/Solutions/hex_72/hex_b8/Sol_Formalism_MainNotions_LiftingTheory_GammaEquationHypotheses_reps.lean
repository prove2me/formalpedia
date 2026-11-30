-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses.reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:06:44.698028+00:00
-- url     : https://prove2.me/submissions/520cf75b-185f-4611-9ae1-98d02b67a324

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
open Finset
variable {O A LL D : Type} [CommRing O] [CommRing A] [Algebra O A] [Field LL] [Algebra O LL]
  [AddCommGroup D] [Module O D] [Module A D] [IsScalarTower O A D]
variable {v : AddValuation LL (WithTop ℚ)} {p : ℕ} {P : A} {U : O} {g : D →ₗ[O] D}
  {N : Submodule O D} {d : ℕ} {b : Fin d → D}
open Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
variable (H : GammaEquationHypotheses v p P U g N b)
include H
namespace Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
theorem _root_.solution (R k : ℕ) (c : ℕ → Fin d → LL)
    (h : ∀ r < R, ∀ m, 0 ≤ v (((p : ℕ) : LL) ^ k * c r m)) :
    ∃ y : ℕ → Fin d → O, ∀ r < R, ∀ m, algebraMap O LL (y r m) = ((p : ℕ) : LL) ^ k * c r m := by
  have : ∀ r m, ∃ yy : O, r < R → algebraMap O LL yy = ((p : ℕ) : LL) ^ k * c r m := by
    intro r m
    by_cases hr : r < R
    · obtain ⟨yy, hyy⟩ := H.v_O _ (h r hr m)
      exact ⟨yy, fun _ => hyy⟩
    · exact ⟨0, fun h' => absurd h' hr⟩
  choose y hy using this
  exact ⟨y, fun r hr m => hy r m hr⟩
end Formalism.MainNotions.LiftingTheory.GammaEquationHypotheses
