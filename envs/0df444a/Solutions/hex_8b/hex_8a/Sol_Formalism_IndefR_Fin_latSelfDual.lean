-- Prove2me | solution 1 for Formalism.IndefR.Fin.latSelfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:04.345999+00:00
-- url     : https://prove2.me/submissions/e14761f6-1951-4cdf-b4df-e823982c7bc8

import Definitions.hex_a9.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatOAnnIffOf
import Definitions.hex_9d.hex_80.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_GlobalDual
import Definitions.hex_9e.hex_ad.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSDa
import Definitions.hex_0e.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDual
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Theorems.hex_5e.hex_50.Thm_Formalism_IndefR_Fin_PDA_globalDual
import Theorems.hex_37.hex_8f.Thm_Formalism_IndefR_Fin_latO_ann_iff_of
import Theorems.hex_9e.hex_95.Thm_Formalism_IndefR_Fin_latO_isCompact
import Theorems.hex_36.hex_eb.Thm_Formalism_IndefR_Fin_latO_isOpen
import Theorems.hex_3a.hex_38.Thm_Formalism_IndefR_Fin_latO_nsmul_mem
import Theorems.hex_88.hex_3f.Thm_Formalism_IndefR_Fin_latO_smul_mem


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
theorem _root_.solution (D : D7) : LatSelfDual D := by
  intro ψ hψ S T ΛS ΛT hS hT
  exact ⟨latO_isCompact S T ΛS ΛT hS hT, latO_isOpen S T ΛS ΛT hS hT,
    fun a ha u hu => latO_smul_mem S T ΛS ΛT ha hu,
    fun x hx => latO_ann_iff_of hψ S T hS hT (latO_nsmul_mem S T ΛS ΛT hS hT)
      (fun γ h => PDA.globalDual S T hS hT γ h) x hx⟩
end Formalism.IndefR.Fin
