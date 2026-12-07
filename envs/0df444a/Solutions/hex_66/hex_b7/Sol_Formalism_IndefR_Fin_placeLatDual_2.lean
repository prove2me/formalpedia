-- Prove2me | solution 2 for Formalism.IndefR.Fin.placeLatDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:10.379864+00:00
-- url     : https://prove2.me/submissions/a4ff15bd-9b4f-4f10-b87c-e1836f1891b2

import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatOAnnIffOf
import Definitions.hex_9d.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDual
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Definitions.hex_0e.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDual
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Theorems.hex_8b.hex_8a.Thm_Formalism_IndefR_Fin_latSelfDual
import Theorems.hex_d8.hex_c2.Thm_Formalism_IndefR_Fin_placeLatDual_of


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
namespace Formalism.IndefR.Fin
theorem _root_.solution (D : D7) : PlaceLatDual D := placeLatDual_of (latSelfDual D)
end Formalism.IndefR.Fin
