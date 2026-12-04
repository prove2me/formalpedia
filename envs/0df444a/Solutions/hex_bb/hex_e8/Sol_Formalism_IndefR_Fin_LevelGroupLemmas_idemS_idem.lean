-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.idemS_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:40:10.356504+00:00
-- url     : https://prove2.me/submissions/4d0dfa39-7419-442f-bb2d-41141ba23a21

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Theorems.hex_40.hex_8b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_sglS_mul_self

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
theorem _root_.solution (A : Finset (HeightOneSpectrum (𝓞 F))) : IsIdempotentElem (idemS A) :=
  Prod.ext (by show (0 : InfiniteAdeleRing F) * 0 = 0; rw [mul_zero]) (sglS_mul_self A)
end Formalism.IndefR.Fin.LevelGroupLemmas
