-- Prove2me | solution 1 for Formalism.IndefR.Eqv.famH_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:36:09.112764+00:00
-- url     : https://prove2.me/submissions/77f22cad-ab77-40df-88d0-c887b069d33f

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_6b.hex_c1.Thm_Formalism_IndefR_Eqv_matA_famH
import Theorems.hex_fe.hex_2f.Thm_Formalism_IndefR_Eqv_infMat_thetaC
import Theorems.hex_64.hex_d8.Thm_Formalism_IndefR_Eqv_matA_inj
import Theorems.hex_07.hex_de.Thm_Formalism_IndefR_Eqv_mem_GinfC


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
theorem _root_.solution (gs : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hgs : IsUnitFam D V gs) (h : GA D V)
    (h1 : h ∈ GinfC V) (h2 : ∀ τ, infMat D.sp.cm.sig V.gram (thetaC D τ) h = gs τ) : h = famH D V gs hgs := by
  apply matA_inj D V
  rw [matA_famH]
  apply mat_ext D
  · intro τ; rw [← infMat_thetaC, h2, psi_famM]
  · rw [fin_famM]; exact (mem_GinfC D V h).mp h1
end Formalism.IndefR.Eqv
