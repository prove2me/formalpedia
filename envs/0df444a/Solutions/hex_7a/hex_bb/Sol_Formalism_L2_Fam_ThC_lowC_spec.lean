-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.lowC_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:11.107585+00:00
-- url     : https://prove2.me/submissions/a0911d0c-fa57-42af-bad9-23146b74d746

import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCW
import Definitions.hex_7e.hex_71.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCP
import Theorems.hex_33.hex_db.Thm_Formalism_L2_Fam_ThC_fixSig_ok


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.Inhab Formalism.BasicNotions.Examples₂
variable {D : D7}
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (hW : WittLow D) (V : HSp D) (hV : V.SigOK) (i : ℕ)
    (h : ∃ C : Matrix (Fin V.rank) (Fin i) D.host.E, IsIsoSub V C) : IsWittLower V (lowC V i) i ∧ (lowC V i).SigOK := by
  unfold lowC
  by_cases e : i = 0
  · subst e
    rw [if_pos rfl]
    obtain ⟨C, hC⟩ := h
    exact ⟨⟨rfl, LinearMap.id, fun _ _ => rfl, C, hC, Subsingleton.elim _ _⟩, hV⟩
  · have h' := hW V i h
    rw [if_neg e, dif_pos h']
    exact ⟨h'.choose_spec, fixSig_ok _⟩
end Formalism.L2.Fam.ThC
