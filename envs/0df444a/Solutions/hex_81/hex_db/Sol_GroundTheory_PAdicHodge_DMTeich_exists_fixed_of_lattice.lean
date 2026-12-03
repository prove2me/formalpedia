-- Prove2me | solution 1 for GroundTheory.PAdicHodge.DMTeich.exists_fixed_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:56.30175+00:00
-- url     : https://prove2.me/submissions/fd1de926-98f1-4dbe-a189-3478d6137f02

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Theorems.hex_c4.hex_db.Thm_GroundTheory_PAdicHodge_DMTeich_exists_fixed
import Theorems.hex_a0.hex_2a.Thm_GroundTheory_PAdicHodge_DMTeich_red_frob_pow
import Theorems.hex_f8.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_DMTeich_frob_pow__0_93499d824e96
import Theorems.hex_27.hex_51.Thm_GroundTheory_PAdicHodge_DMTeich_ofCoord_eq_zero
import Theorems.hex_00.hex_ad.Thm_GroundTheory_PAdicHodge_DMTeich_map_ofCoord
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]
namespace GroundTheory.PAdicHodge.DMTeich
theorem _root_.solution [IsAlgClosed L] (U : FixedUnif F) (e : ℕ) (he : 0 < e) (g : H →+ H)
    (hg : ∀ (a : T.B) (x : H), g (a • x) = (⇑F.toB)^[e] a • g x)
    {n : ℕ} (b : Fin n → H) (hb : LinearIndependent T.B b)
    (A : Matrix (Fin n) (Fin n) Γ)
    (hA : ∀ j, g (b j) = ∑ i, algebraMap Γ T.B (A i j) • b i)
    (x₀ : Fin n → Γ)
    (hx₀ : ∀ N, redV T ((⇑(matOp A ((F.φ : Γ →+* Γ) ^ e)))^[N] x₀) ≠ 0) :
    ∃ y : Fin n → Γ, redV T y ≠ 0 ∧ ofCoord T b y ≠ 0 ∧
      g (ofCoord T b y) = ofCoord T b y := by
  obtain ⟨y, hy, hy0⟩ := exists_fixed U (Nat.mul_pos U.a_pos he) A (red_frob_pow e)
    (frob_pow_ϖ0 (U := U) e) x₀ hx₀
  refine ⟨y, hy0, fun h => hy0 ?_, by rw [map_ofCoord e g hg b A hA, hy]⟩
  rw [ofCoord_eq_zero hb h]
  funext i
  simp [redV]
end GroundTheory.PAdicHodge.DMTeich
