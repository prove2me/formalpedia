-- Prove2me | solution 2 for Formalism.IndefR.Fin.Refl.jF_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:54:12.987559+00:00
-- url     : https://prove2.me/submissions/822a3361-129f-44b2-8c0f-b297caa21fc2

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
theorem solution (v : HeightOneSpectrum (𝓞 F)) (y : v.adicCompletion F) (w : InfinitePlace F) : (jF v y).1 w = 0 := by 
  rfl
