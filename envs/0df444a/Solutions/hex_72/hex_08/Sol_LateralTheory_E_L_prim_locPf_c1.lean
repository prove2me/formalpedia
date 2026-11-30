-- Prove2me | solution 1 for LateralTheory.E.L_prim_locPf.c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:52.752294+00:00
-- url     : https://prove2.me/submissions/81521f3e-8b9a-4da3-91dd-40c029a0f03d

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Theorems.hex_41.hex_7f.Thm_P2M_LateralTheory_E_L_prim_locPf_loc_mono__5410864c0338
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf
namespace LateralTheory.E.L_prim_locPf
theorem _root_.solution (hE : EtRoot) (q : ℕ) [NeZero q] (U : Scheme.{0}) (hq : IsUnit (q : Γ(U, ⊤))) :
    Loc U fun V _ => Nonempty (Prim q Γ(V, ⊤)) := by
  have hsep : (Polynomial.cyclotomic q Γ(U, ⊤)).Separable := by
    have h1 := Polynomial.separable_X_pow_sub_C_unit (1 : (Γ(U, ⊤))ˣ) hq
    rw [Units.val_one, map_one] at h1
    exact h1.of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one q _)
  have hdeg : Nontrivial Γ(U, ⊤) → 0 < (Polynomial.cyclotomic q Γ(U, ⊤)).natDegree := by
    intro _; rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  refine loc_mono' (hE U _ (Polynomial.cyclotomic.monic q _) hdeg hsep) fun V g ⟨t, ht⟩ => ?_
  have hqV : IsUnit (q : Γ(V, ⊤)) := by simpa using hq.map g.appTop.hom
  refine ⟨⟨t, hqV, ?_⟩⟩
  rw [Polynomial.map_cyclotomic] at ht
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
  exact ht
end LateralTheory.E.L_prim_locPf
