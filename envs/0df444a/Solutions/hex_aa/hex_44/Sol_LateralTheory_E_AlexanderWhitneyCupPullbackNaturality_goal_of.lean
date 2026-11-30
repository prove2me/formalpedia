-- Prove2me | solution 1 for LateralTheory.E.AlexanderWhitneyCupPullbackNaturality.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:04:51.498354+00:00
-- url     : https://prove2.me/submissions/8518fbe4-bb33-4723-943e-3b932f27c3ad

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Theorems.hex_88.hex_09.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_pull_mk
import Theorems.hex_1d.hex_94.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_sub_map
import Theorems.hex_a9.hex_6f.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_inv_pull
import Theorems.hex_45.hex_b0.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_units_map_comp
import Theorems.hex_41.hex_c7.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_ev_pcoc
import Theorems.hex_8d.hex_89.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_cup_nat
import Theorems.hex_02.hex_fc.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_one_eq
import Theorems.hex_9f.hex_7f.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_c1_eq
import Theorems.hex_1a.hex_6e.Thm_LateralTheory_E_AlexanderWhitneyCupPullbackNaturality_kum_eq
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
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
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
namespace LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
theorem _root_.solution (h1 : LeafEvPull) (h2 : LeafCupAW) (h3 : LeafCupSpec) (h4 : LeafOneEx) (h5 : LeafOneUniq) (h6 : ChernClassExists)
    (h7 : ChernClassUnique) (h8 : LeafKumEx) (h9 : LeafKumUniq) : LateralTheory.E.D2.LeafA6nat := by
  intro q _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E E' f n m i j a b
    exact cup_nat h1 h2 h3 (twPair q i j) f rfl a b
  · intro E E' f h'
    obtain ⟨α, hα⟩ := h4 q E' h'
    rw [one_eq h1 h4 h5 h' α hα, pull_mk, one_eq h1 h4 h5 (inv_pull f h') (pcoc f α)]
    intro U x ζ
    exact (ev_pcoc h1 f α 0 0 _ U x).trans (hα U _ ζ)
  · intro E E' f L h'
    obtain ⟨γ, hγ⟩ := h6 q L h'
    rw [c1_eq h1 h6 h7 L h' γ hγ, pull_mk, c1_eq h1 h6 h7 (f ≫ L) (inv_pull f h') (pcoc f γ)]
    refine ⟨fun U x => ?_, fun U x v hv => ?_, fun U x v w hv hw => ?_⟩
    · exact (ev_pcoc h1 f γ 0 2 _ U x).trans (hγ.1 U _)
    · exact (ev_pcoc h1 f γ 1 1 _ U x).trans (hγ.2.1 U _ v hv)
    · refine (ev_pcoc h1 f γ 2 0 _ U x).trans (hγ.2.2 U _ v w ?_ ?_)
      · rw [sub_map]; exact hv
      · rw [sub_map]; exact hw
  · intro Y X f u hq
    have hq' : IsUnit (q : Γ(Y, ⊤)) := by simpa using hq.map f.appTop.hom
    obtain ⟨γ, hγ⟩ := h8 q u hq
    rw [kum_eq h1 h8 h9 u hq γ hγ, pull_mk, kum_eq h1 h8 h9 _ hq' (pcoc (sch.map f) γ)]
    refine ⟨fun U x => ?_, fun U x v hv => ?_⟩
    · exact (ev_pcoc h1 (sch.map f) γ 1 0 _ U x).trans (hγ.1 U (x ≫ f))
    · exact (ev_pcoc h1 (sch.map f) γ 0 1 _ U x).trans (hγ.2 U (x ≫ f) v (hv.trans (units_map_comp x f u).symm))
end LateralTheory.E.AlexanderWhitneyCupPullbackNaturality
