-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.eqv_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:02:52.657273+00:00
-- url     : https://prove2.me/submissions/19b6c2b3-eb0f-4cea-a6ec-fcce704ef009

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant
import Theorems.hex_ac.hex_9f.Thm_UpperTheory_Cb_BimoduleProjections_bm_fst
import Theorems.hex_2e.hex_ba.Thm_UpperTheory_Cb_BimoduleProjections_bm_snd
import Theorems.hex_a1.hex_fe.Thm_UpperTheory_Cb_BimoduleProjections_fib_fst
import Theorems.hex_c0.hex_dc.Thm_UpperTheory_Cb_BimoduleProjections_fib_snd
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_ab.hex_01.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_cancel
import Theorems.hex_90.hex_20.Thm_LateralTheory_KummerTheory_AlgExtPf_eqv_sch_iso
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


attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.bm_snd
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_fst
attribute [reassoc] UpperTheory.Cb.BimoduleProjections.fib_snd

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution {q : ℕ} {i : ℤ} {S S' : Scheme.{0}} (a : S' ⟶ S)
    (h : Eqv _ (sch.map (pullback.fst (𝟙 S) a)) (tw q i)) : Eqv _ (sch.map a) (tw q i) := by
  have e : pullback.fst (𝟙 S) a = pullback.snd (𝟙 S) a ≫ a := by simpa using pullback.condition (f := 𝟙 S) (g := a)
  rw [e, Functor.map_comp] at h
  exact LateralTheory.KummerTheory.AlgExtPf.eqv_cancel _ h (LateralTheory.KummerTheory.AlgExtPf.eqv_sch_iso _ _)
end UpperTheory.Cb.BimoduleProjections
