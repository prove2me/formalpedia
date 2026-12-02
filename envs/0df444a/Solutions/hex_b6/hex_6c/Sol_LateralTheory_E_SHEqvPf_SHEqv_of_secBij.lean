-- Prove2me | solution 1 for LateralTheory.E.SHEqvPf.SHEqv_of_secBij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:40:24.908764+00:00
-- url     : https://prove2.me/submissions/66753c7c-a6ff-4f92-a929-3379df455fec

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Theorems.hex_04.hex_a5.Thm_LateralTheory_E_SHEqvPf_bij_of_subsingleton
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SHEqvPf
open LateralTheory.E.t_E3Cut
namespace LateralTheory.E.SHEqvPf
theorem _root_.solution (hSec : SHSection) (hB : SecBij) : SHEqv := by
  intro hyp q _ i A B f hq hA hBs n
  obtain ⟨_, _, _, _, _, hA9, _, hB2, _⟩ := hyp
  obtain ⟨hneg, e, he, -⟩ := hA9 (ZMod q) (tw q i)
  rcases lt_trichotomy n 0 with h | h | h
  · haveI := hneg (sch.obj (Spec A)) n h
    haveI := hneg (sch.obj (Spec B)) n h
    exact bij_of_subsingleton _
  · subst h
    have key : ⇑(pull (ZMod q) (sch.map (Spec.map f)) (tw q i) 0) =
        (e (Spec B)) ∘ (fun s : Sec (tw q i) (Spec A) => Sec.res (Spec.map f) s) ∘ (e (Spec A)).symm := by
      funext x
      simp only [Function.comp]
      rw [← he]
      simp
    show Function.Bijective (pull (ZMod q) (sch.map (Spec.map f)) (tw q i) 0)
    rw [key]
    exact (e _).bijective.comp ((hB hSec q i f hq hA hBs).comp (e _).symm.bijective)
  · haveI := hB2 (ZMod q) A hA (tw q i) n h
    haveI := hB2 (ZMod q) B hBs (tw q i) n h
    exact bij_of_subsingleton _
end LateralTheory.E.SHEqvPf
