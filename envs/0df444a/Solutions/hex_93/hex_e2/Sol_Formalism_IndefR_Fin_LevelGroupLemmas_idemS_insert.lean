-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.idemS_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:39.729482+00:00
-- url     : https://prove2.me/submissions/60d5c988-1dde-460a-bdb2-efc1ff59cdce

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
theorem _root_.solution {A : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ A) :
    idemS (insert v A) = idemS A + sA v 1 := by
  refine Prod.ext (by show (0 : InfiniteAdeleRing F) = 0 + 0; rw [add_zero]) ?_
  show sglS (insert v A) = sglS A + sglV v 1
  unfold sglS
  rw [Finset.sum_insert hv, add_comm]
end Formalism.IndefR.Fin.LevelGroupLemmas
