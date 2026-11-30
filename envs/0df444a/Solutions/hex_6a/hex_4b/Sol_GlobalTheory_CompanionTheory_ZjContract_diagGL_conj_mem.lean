-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZjContract.diagGL_conj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:36:24.018036+00:00
-- url     : https://prove2.me/submissions/ff7f3c96-3ec3-4b1d-8fdb-c9c393208197

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_ae.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractingCentralUnipotentCongruence
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a2.hex_91.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentRadical
import Theorems.hex_06.hex_11.Thm_GroundTheory_Automorphic_Parabolic_diagGL_conj_apply
import Theorems.hex_b1.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_diagGL_mem_levi
import Theorems.hex_45.hex_d3.Thm_GroundTheory_Automorphic_Parabolic_mem_congruenceSubgroup_of_le
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZjContract
open GroundTheory.Automorphic GroundTheory.Automorphic.Parabolic GroundTheory.Automorphic.GLnLocal
open GroundTheory.Automorphic.Iwasawa ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.ZjContract
theorem _root_.solution {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α} {m : ℕ}
    (D : Fin n → kˣ)
    (hlt : ∀ i l, β i < β l → valuation k ((D i : k) * ((D l)⁻¹ : kˣ)) ≤ 1)
    (heq : ∀ i l, β i = β l → D i = D l)
    {u : GL (Fin n) k} (hu : u ∈ congruenceSubgroup k n m ⊓ unipotentRadical k n β) :
    diagGL k n D * u * (diagGL k n D)⁻¹ ∈
      congruenceSubgroup k n m ⊓ unipotentRadical k n β := by
  have hb : ∀ w ∈ congruenceSubgroup k n m ⊓ unipotentRadical k n β, ∀ i l,
      valuation k ((diagGL k n D * w * (diagGL k n D)⁻¹ : GL (Fin n) k) i l -
        (1 : Matrix (Fin n) (Fin n) k) i l) ≤
          valuation k ((uniformizer k : 𝒪[k]) : k) ^ m := by
    intro w hw i l
    obtain ⟨hwK, hwN⟩ := Subgroup.mem_inf.1 hw
    obtain ⟨hwP, hw1⟩ := mem_unipotentRadical.1 hwN
    rw [diagGL_conj_apply]
    rcases lt_trichotomy (β i) (β l) with h | h | h
    · have hil : i ≠ l := fun e => h.ne (by rw [e])
      have hK := ((mem_congruenceSubgroup_iff k n).1 hwK).2 i l
      rw [one_apply_ne hil, sub_zero] at hK ⊢
      have e : (D i : k) * w i l * (((D l)⁻¹ : kˣ) : k) =
          ((D i : k) * (((D l)⁻¹ : kˣ) : k)) * w i l := by ring
      rw [e, map_mul]
      exact (mul_le_mul' (hlt i l h) hK).trans (by rw [one_mul])
    · rw [hw1 i l h, heq i l h]
      have : (D l : k) * (1 : Matrix (Fin n) (Fin n) k) i l * (((D l)⁻¹ : kˣ) : k) =
          (1 : Matrix (Fin n) (Fin n) k) i l := by
        rw [mul_right_comm, Units.mul_inv, one_mul]
      rw [this, sub_self, map_zero]
      exact zero_le
    · have hil : i ≠ l := fun e => h.ne' (by rw [e])
      have h0 : w i l = 0 := hwP h
      rw [h0, mul_zero, zero_mul, one_apply_ne hil, sub_zero, map_zero]
      exact zero_le
  have hP : diagGL k n D ∈ blockUpper k n β := levi_le_blockUpper (diagGL_mem_levi D)
  refine Subgroup.mem_inf.2 ⟨mem_congruenceSubgroup_of_le (hb u hu) ?_,
    conj_mem_unipotentRadical hP (Subgroup.mem_inf.1 hu).2⟩
  have : (diagGL k n D * u * (diagGL k n D)⁻¹)⁻¹ =
      diagGL k n D * u⁻¹ * (diagGL k n D)⁻¹ := by group
  rw [this]
  exact hb _ (Subgroup.inv_mem _ hu)
end GlobalTheory.CompanionTheory.ZjContract
