-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_factor_annulus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:27:46.788585+00:00
-- url     : https://prove2.me/submissions/5babcfaa-f0b4-4539-8dc9-7de36dcf8e04

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_d6.hex_66.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_nil
import Theorems.hex_a3.hex_06.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_cons
import Theorems.hex_7b.hex_77.Thm_GroundTheory_PAdicHodge_TeichLift_mult_sum_nonneg
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_8c.hex_f6.Thm_GroundTheory_PAdicHodge_TeichLift_idx_mul
import Theorems.hex_98.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_idx_ptExt
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
import Theorems.hex_16.hex_55.Thm_GroundTheory_PAdicHodge_TeichLift_ptExt_ne_zero
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (hRE : T.RootExists) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < ρ0) :
    ∀ {x : T.RobbaExt ρ0}, x ≠ 0 → ∃ (l : List T.Pt) (y : T.RobbaExt ρ0),
      (∀ P ∈ l, a ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ b) ∧ x = T.ptProd ρ0 l * y ∧ y ≠ 0 ∧
        ∀ σ, a ≤ σ → σ ≤ b → T.mult y σ = 0 := by
  suffices H : ∀ M : ℕ, ∀ x : T.RobbaExt ρ0, x ≠ 0 → T.highIdx x b - T.lowIdx x a = M →
      ∃ (l : List T.Pt) (y : T.RobbaExt ρ0),
        (∀ P ∈ l, a ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ b) ∧ x = T.ptProd ρ0 l * y ∧ y ≠ 0 ∧
          ∀ σ, a ≤ σ → σ ≤ b → T.mult y σ = 0 by
    intro x hx
    exact H _ x hx (Int.toNat_of_nonneg (T.mult_sum_nonneg hx ha hab hb)).symm
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro x hx hM
  by_cases hz : ∀ σ, a ≤ σ → σ ≤ b → T.mult x σ = 0
  · exact ⟨[], x, by simp, by rw [ptProd_nil, one_mul], hx, hz⟩
  push_neg at hz
  obtain ⟨σ, hσa, hσb, hσm⟩ := hz
  have hσ1 : 1 ≤ T.mult x σ := by
    have := T.mult_nonneg x σ
    omega
  obtain ⟨ξ, hξ, hr, y', hxy⟩ := hRE ρ0 x hx σ (ha.trans_le hσa) (hσb.trans_lt hb) hσ1
  have hy'0 : y' ≠ 0 := by rintro rfl; rw [mul_zero] at hxy; exact hx hxy
  have hξ0 := T.ptExt_ne_zero (ρ0 := ρ0) hξ
  have hia := T.idx_mul hξ0 hy'0 ⟨ha, hab.trans_lt hb⟩
  have hib := T.idx_mul hξ0 hy'0 ⟨ha.trans_le hab, hb⟩
  have hla := (T.idx_ptExt (ρ0 := ρ0) hξ ⟨ha, hab.trans_lt hb⟩).1
  have hhb := (T.idx_ptExt (ρ0 := ρ0) hξ ⟨ha.trans_le hab, hb⟩).2
  rw [if_pos (hr ▸ hσa)] at hla
  rw [if_neg (not_lt.2 (hr ▸ hσb))] at hhb
  rw [← hxy] at hia hib
  have hM' : T.highIdx y' b - T.lowIdx y' a = (M - 1 : ℕ) := by
    have hnn := T.mult_sum_nonneg hy'0 ha hab hb
    have : T.highIdx y' b - T.lowIdx y' a + 1 = M := by
      rw [← hM, hib.2, hia.1, hla, hhb]; ring
    omega
  have hMpos : 0 < M := by
    have hnn := T.mult_sum_nonneg hy'0 ha hab hb
    have : T.highIdx y' b - T.lowIdx y' a + 1 = M := by
      rw [← hM, hib.2, hia.1, hla, hhb]; ring
    omega
  obtain ⟨l, y, hl, hy'e, hy0, hym⟩ := ih (M - 1) (by omega) y' hy'0 hM'
  refine ⟨⟨ξ, hξ⟩ :: l, y, ?_, ?_, hy0, hym⟩
  · intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact ⟨hr ▸ hσa, hr ▸ hσb⟩
    · exact hl P hP
  · rw [ptProd_cons, hxy, hy'e, mul_assoc]
end GroundTheory.PAdicHodge.TeichLift
