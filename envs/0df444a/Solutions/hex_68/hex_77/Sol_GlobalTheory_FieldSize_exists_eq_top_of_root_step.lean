-- Prove2me | solution 1 for GlobalTheory.FieldSize.exists_eq_top_of_root_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:47:37.327904+00:00
-- url     : https://prove2.me/submissions/a34cd373-13cd-43d6-a700-7e8abc4704df

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.Mem
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize
namespace GlobalTheory.FieldSize
theorem _root_.solution {G ι : Type} [CommGroup G] [Finite G] [Preorder ι] (C : ι → Subgroup G)
    (hC : Monotone C) (S : ι → ℝ → Prop) (hS : ∀ i s t, s ≤ t → S i s → S i t)
    (step : ∀ i t (c : G) (k : ℕ), S i t → 0 < k → c ^ k ∈ C i → ∃ j, i ≤ j ∧ S j (t + Real.log k) ∧ c ∈ C j) :
    ∀ (m : ℕ) (i : ι) (t : ℝ), (C i).index = m → S i t → ∃ j, i ≤ j ∧ S j (t + Real.log m) ∧ C j = ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i t hm hi
    by_cases htop : C i = ⊤
    · exact ⟨i, le_rfl, hS i t _ (le_add_of_nonneg_right (Real.log_natCast_nonneg m)) hi, htop⟩
    obtain ⟨c, hc⟩ : ∃ c, c ∉ C i := by
      by_contra h
      push Not at h
      exact htop (eq_top_iff.2 fun x _ => h x)
    set D : Subgroup G := C i ⊔ Subgroup.zpowers c with hD
    have hle : C i ≤ D := le_sup_left
    have hcD : c ∈ D := (le_sup_right : Subgroup.zpowers c ≤ D) (Subgroup.mem_zpowers c)
    have hmul := Subgroup.relIndex_mul_index hle
    set k := (C i).relIndex D with hk
    have hm0 : m ≠ 0 := hm ▸ Subgroup.index_ne_zero_of_finite
    have hk0 : k ≠ 0 := by
      intro h
      rw [h, zero_mul, hm] at hmul
      exact hm0 hmul.symm
    have hk1 : k ≠ 1 := fun h => hc (Subgroup.relIndex_eq_one.1 h hcD)
    obtain ⟨j, hij, hj, hcj⟩ := step i t c k hi (Nat.pos_of_ne_zero hk0) (Subgroup.pow_relIndex_mem _ hcD)
    have hDj : D ≤ C j := sup_le (hC hij) ((Subgroup.zpowers_le_of_mem hcj))
    have hD0 : D.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hj0 : (C j).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hidx : (C j).index ≤ D.index := Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (Subgroup.index_dvd_of_le hDj)
    have hlt : (C j).index < m := by
      rw [← hm, ← hmul]
      have : 2 ≤ k := by omega
      have := Nat.pos_of_ne_zero hD0
      nlinarith
    obtain ⟨l, hjl, hl, hl'⟩ := ih _ hlt j _ rfl hj
    refine ⟨l, hij.trans hjl, hS l _ _ ?_ hl, hl'⟩
    rw [add_assoc, ← Real.log_mul (by exact_mod_cast hk0) (by exact_mod_cast hj0)]
    refine add_le_add le_rfl (Real.log_le_log (by positivity) ?_)
    rw [← hm, ← hmul]
    exact_mod_cast Nat.mul_le_mul_left k hidx
end GlobalTheory.FieldSize
