-- Prove2me | solution 2 for Formalism.IndefR.Fin.cA_incA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:36.41204+00:00
-- url     : https://prove2.me/submissions/70753758-beaa-4e19-ba4b-07e67ce84fee

import Definitions.hex_f2.hex_e0.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemLoc
import Definitions.hex_70.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemElt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (v : HeightOneSpectrum (𝓞 D.host.F))
theorem solution (w : D.host.E) : cA D (incA D w) = incA D (star w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
