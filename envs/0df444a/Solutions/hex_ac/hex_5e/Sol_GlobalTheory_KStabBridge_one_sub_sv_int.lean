-- Prove2me | solution 1 for GlobalTheory.KStabBridge.one_sub_sv_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:45:20.795746+00:00
-- url     : https://prove2.me/submissions/cc3100bd-6d45-4621-8db0-cb49ff8a2811

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Theorems.hex_cf.hex_f1.Thm_GlobalTheory_KStabBridge_evalV_sv_same
import Theorems.hex_0a.hex_46.Thm_GlobalTheory_KStabBridge_evalV_sv_ne
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KStabBridge
variable {D : D7}
namespace GlobalTheory.KStabBridge
theorem _root_.solution (v : Pl D) : 1 - singleV D.host.F v 1 ∈ intAf D.host.F := fun w => by
  rw [map_sub, map_one]
  by_cases h : w = v
  · subst h; rw [evalV_sv_same, sub_self]; exact zero_mem _
  · rw [evalV_sv_ne h, sub_zero]; exact one_mem _
end GlobalTheory.KStabBridge
