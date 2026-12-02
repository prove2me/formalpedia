-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.bd_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T13:51:06.899928+00:00
-- url     : https://prove2.me/submissions/8d2c737e-b96a-42c2-9a9e-48e19f7a26cf

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Theorems.hex_5c.hex_16.Thm_LateralTheory_KummerTheory_AW_face_split
import Theorems.hex_37.hex_fd.Thm_LateralTheory_KummerTheory_AW_sub_congr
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
theorem _root_.solution (F : ∀ p q : ℕ, Sx E p U → Sx E q U → G) (c c' : ℕ → ℤ) (hc : ∀ p, c' (p + 1) = c p) (M : ℕ) (x : Sx E M U) :
    bd (fun N y => ∑ p : Fin (N + 1), c p • F p (N - p) (y.sub 0 p (by omega)) (y.sub p (N - p) (by omega))) M x =
      ∑ p : Fin (M + 1), (c' p • bd (fun a y => F a (M - p) y (x.sub p (M - p) (by omega))) p (x.sub 0 p (by omega)) +
        c p • (-1 : ℤ) ^ (p : ℕ) • bd (fun b z => F p b (x.sub 0 p (by omega)) z) (M - p) (x.sub p (M - p) (by omega))) := by
  cases M with
  | zero => simp [bd]
  | succ N =>
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ (n := N + 1), Fin.sum_univ_castSucc (n := N + 1),
      sub_congr x (bd _) _ (show N + 1 - (Fin.last (N + 1) : ℕ) = 0 by simp)]
    change ∑ i : Fin (N + 2), _ = (_ • (0 : G) + _) + (_ + _ • _ • (0 : G))
    simp only [smul_zero, zero_add, add_zero, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have := p.2
    simp only [smul_comm _ (c p)]
    rw [← Finset.smul_sum, face_split x p (N - p) (by omega) (F p (N - p)), smul_add]
    congr 1
    · rw [← hc]
      exact congrArg _ (sub_congr x (fun q z => bd (fun a y => F a q y z) (p + 1) (x.sub 0 (p + 1) (by omega))) (p + 1)
        (show N - p = N + 1 - (p + 1) by omega) _)
    · exact congrArg _ (congrArg _ (sub_congr x (bd (fun b z => F p b (x.sub 0 p (by omega)) z)) p
        (show N - p + 1 = N + 1 - p by omega) _))
end LateralTheory.KummerTheory.AW
