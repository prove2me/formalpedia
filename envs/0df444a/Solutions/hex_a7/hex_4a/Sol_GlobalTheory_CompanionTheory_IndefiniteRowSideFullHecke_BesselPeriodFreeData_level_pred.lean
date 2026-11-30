-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.level_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:57:01.238553+00:00
-- url     : https://prove2.me/submissions/8621931e-e1cb-4aa5-96ac-657d93cae564

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_UnfDefs
import Definitions.hex_78.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_BesPerSt
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_aa.hex_3c.Def_Development_AutomorphicSpectrum_ParallelStatements_FiniteSums_BesselPeriodFreeData
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv Formalism.IndefR.Mi
  Formalism.IndefR.Mult MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
theorem _root_.solution {X : ℕ → Type} [∀ j, MeasurableSpace (X j)] (α : ∀ j, Measure (X j)) (n : ℕ)
    (f : (∀ j, X j) → ℂ) (j : ℕ) (hj : j + 1 ≤ n) (x : ∀ j, X j) :
    level α n f j x = ∫ t, level α n f (j + 1) (Function.update x (j + 1) t) ∂(α (j + 1)) := by
  have key : ∀ d k, n - d = k → partInt α n f (d + 1) x = ∫ t, partInt α n f d (Function.update x k t) ∂(α k) := by
    intro d k h; subst h; rfl
  have h1 : n - j = (n - (j + 1)) + 1 := by omega
  unfold level
  rw [h1]
  exact key _ _ (by omega)
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
