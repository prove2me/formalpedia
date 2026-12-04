-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.evalV_sglS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:39:02.611237+00:00
-- url     : https://prove2.me/submissions/30165d72-6eec-450c-a6af-43570949facf

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Filter Topology Classical
open scoped TensorProduct
open Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (A : Finset (HeightOneSpectrum (𝓞 F))) (w : HeightOneSpectrum (𝓞 F)) :
    evalV F w (sglS A) = if w ∈ A then 1 else 0 := by
  classical
  unfold sglS
  rw [map_sum]
  have : ∀ v ∈ A, evalV F w (sglV v (1 : v.adicCompletion F)) = if w = v then 1 else 0 := by
    intro v _
    by_cases h : w = v
    · subst h; rw [sglV_same, if_pos rfl]
    · rw [sglV_ne v _ h, if_neg h]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
end Formalism.IndefR.Fin.LevelGroupLemmas
