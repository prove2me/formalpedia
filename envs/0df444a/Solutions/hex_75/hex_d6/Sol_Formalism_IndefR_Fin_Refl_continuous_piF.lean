-- Prove2me | solution 1 for Formalism.IndefR.Fin.Refl.continuous_piF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:49.644466+00:00
-- url     : https://prove2.me/submissions/ef5392ee-178f-4ef2-8ea7-09deacc279ef

import Definitions.hex_1b.hex_10.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SecondCharacterFact
import Definitions.hex_6f.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_UniqPlugPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
  IsDedekindDomain NumberField Topology Filter Formalism.IndefR.Fin.U1
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Refl
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Fin.Refl
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : Continuous (piF v) := (RestrictedProduct.continuous_eval v).comp continuous_snd
end Formalism.IndefR.Fin.Refl
