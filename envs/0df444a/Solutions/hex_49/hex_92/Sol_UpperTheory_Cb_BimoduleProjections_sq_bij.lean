-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.sq_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:19.209781+00:00
-- url     : https://prove2.me/submissions/a318acc1-9f6c-47b0-a695-06942707872d

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_1d.hex_25.Thm_LateralTheory_E_E4_pl_comp
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution (q : ℕ) (i m : ℤ) {P P' Q Q' : Scheme.{0}} (f1 : P' ⟶ P) (f2 : Q' ⟶ Q) (u : P ⟶ Q) (v : P' ⟶ Q')
    (h : f1 ≫ u = v ≫ f2) (b1 : Function.Bijective (pl q i f1 m)) (b2 : Function.Bijective (pl q i f2 m)) :
    Function.Bijective (pl q i u m) ↔ Function.Bijective (pl q i v m) := by
  have key : (pl q i f1 m) ∘ (pl q i u m) = (pl q i v m) ∘ (pl q i f2 m) := funext fun x => by
    simp only [Function.comp]
    rw [← pl_comp, h, pl_comp]
  constructor
  · intro hu
    exact (Function.Bijective.of_comp_iff _ b2).1 (key ▸ b1.comp hu)
  · intro hv
    exact (Function.Bijective.of_comp_iff' b1 _).1 (key ▸ hv.comp b2)
end UpperTheory.Cb.BimoduleProjections
