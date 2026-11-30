-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.face_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:29:08.874401+00:00
-- url     : https://prove2.me/submissions/441fe7f6-b33f-4357-9aa2-7790cdcb8018

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Theorems.hex_46.hex_33.Thm_LateralTheory_KummerTheory_AW_face_sub_le
import Theorems.hex_cb.hex_fe.Thm_LateralTheory_KummerTheory_AW_face_sub_gt
import Theorems.hex_ac.hex_de.Thm_LateralTheory_KummerTheory_AW_face_sub_mid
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
variable {U : Scheme.{0}} {G : Type*} [AddCommGroup G]
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution {N : ℕ} (x : Sx E (N + 1) U) (p q : ℕ) (h : p + q = N) (f : Sx E p U → Sx E q U → G) :
    ∑ i : Fin (N + 2), (-1 : ℤ) ^ (i : ℕ) • f ((x.face i).sub 0 p (by omega)) ((x.face i).sub p q (by omega)) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • f ((x.sub 0 (p + 1) (by omega)).face i) (x.sub (p + 1) q (by omega)) +
      (-1 : ℤ) ^ p • ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) • f (x.sub 0 p (by omega)) ((x.sub p (q + 1) (by omega)).face j) := by
  rw [← Fin.sum_congr' _ (show (p + 1) + (q + 1) = N + 2 by omega), Fin.sum_univ_add, Fin.sum_univ_castSucc (n := p + 1),
    Fin.sum_univ_succ (n := q + 1), smul_add, Finset.smul_sum]
  have e1 : (x.sub 0 (p + 1) (by omega)).face (Fin.last (p + 1)) = x.sub 0 p (by omega) :=
    (face_sub_mid x ⟨p + 1, by omega⟩ 0 p (by omega) _ (by simp)).symm.trans (face_sub_gt x _ 0 p _ (by simp))
  have e2 : (x.sub p (q + 1) (by omega)).face 0 = x.sub (p + 1) q (by omega) :=
    (face_sub_mid x ⟨p, by omega⟩ p q (by omega) _ (by simp)).symm.trans (face_sub_le x _ p q _ (by simp))
  rw [e1, e2]
  have c : ∀ a b c d : G, b + c = 0 → a + d = a + b + (c + d) := fun a b c d h => by
    rw [add_assoc, ← add_assoc b, h, zero_add]
  refine Eq.trans ?_ (c _ _ _ _ (by simp [pow_succ]))
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    rw [face_sub_mid x _ 0 p _ i.castSucc (by simp), face_sub_le x _ p q _ (by simp; omega)]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [face_sub_mid x _ p q _ j.succ (by simp; omega), face_sub_gt x _ 0 p _ (by simp; omega), smul_smul, ← pow_add]
    congr 2
    simp; omega
end LateralTheory.KummerTheory.AW
