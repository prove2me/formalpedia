-- Prove2me | solution 1 for Formalism.IndefR.Eqv.matA_famH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:44.814196+00:00
-- url     : https://prove2.me/submissions/598010c1-ad28-4566-bd8c-0259bce8578d

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
variable (V : HSp D)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hgs : IsUnitFam D V gs) :
    matA D V (famH D V gs hgs) = famM D V gs := rfl
end Formalism.IndefR.Eqv
