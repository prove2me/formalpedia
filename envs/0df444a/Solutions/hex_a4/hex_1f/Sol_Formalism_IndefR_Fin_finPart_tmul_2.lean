-- Prove2me | solution 2 for Formalism.IndefR.Fin.finPart_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:17:54.220293+00:00
-- url     : https://prove2.me/submissions/3a75d1ab-bf2a-43f2-814a-bb247e32d372

import Definitions.hex_ad.hex_d7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemFin
import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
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
open Formalism.IndefR.Datum
variable {D : D7}
theorem solution (x : AF D.host.F) (z : D.host.E) : finPart D (x ⊗ₜ[D.host.F] z) = sndA D.host.F x ⊗ₜ[D.host.F] z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
