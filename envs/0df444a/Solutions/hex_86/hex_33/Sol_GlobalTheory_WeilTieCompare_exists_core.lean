-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.exists_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:05.767335+00:00
-- url     : https://prove2.me/submissions/808d07dc-7b7f-4bd1-bf65-0371c3e5719a

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_9d.hex_fd.Thm_GlobalTheory_WeilTieCompare_exists_core_with
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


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
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution (Wl : WeilTied D X T) (hm : ExactModulus Wl) (hc : Converges Wl) (he : EqualRank T Wl.ψ) :
    ∃ C : SplittingKernelQuotients.Core T, Match Wl C :=
  (exists_core_with Wl hm hc (P := fun _ _ _ => True) fun A B hr => (he A B hr).imp fun _ h => ⟨trivial, h⟩).imp
    fun _ h => h.1
end GlobalTheory.WeilTieCompare
