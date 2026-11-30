-- Prove2me | solution 1 for B66P0205.ordered_sampling_total_variation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:28:44.983186+00:00
-- url     : https://prove2.me/submissions/68e005d2-6fb3-40f8-be47-82eff8078b19

import Definitions.hex_b7.hex_cb.Def_B66P0205
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open B66P0205

/--
The exact finite L1 calculation for conditioning a uniform law on a subset.
There are `e` points in the conditioned event and `n-e` outside it: on the
event the two point masses are `1/n` and `1/e`, and off it they are `1/n`
and zero. Thus this is the finite total-variation sum, not an assumed
collision-probability identity.
-/
def conditioningTVFromCounts (n e : Nat) : ℚ :=
  (1 / 2 : ℚ) *
    ((e : ℚ) * |1 / (n : ℚ) - 1 / (e : ℚ)| +
      ((n - e : Nat) : ℚ) * |1 / (n : ℚ)|)

private theorem count_injective (N r : Nat) : (distinct N r).card = N.descFactorial r := by
  classical
  let eqv : ↥(distinct N r) ≃ (Fin r ↪ Fin N) :=
    { toFun := fun s => ⟨s.val, (Finset.mem_filter.mp s.property).2⟩
      invFun := fun e => ⟨e.toFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.injective⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr eqv, Fintype.card_embedding_eq]
  simp

/-- Helper: evaluating the finite L1 sum gives the omitted mass. -/
theorem conditioningTVFromCounts_eq_omitted_mass
    (n e : Nat) (he : 0 < e) (hen : e ≤ n) :
    conditioningTVFromCounts n e = 1 - (e : ℚ) / (n : ℚ) := by
  have hn : 0 < n := Nat.lt_of_lt_of_le he hen
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have heq : (0 : ℚ) < (e : ℚ) := by exact_mod_cast he
  have hratio : 1 / (n : ℚ) ≤ 1 / (e : ℚ) := one_div_le_one_div_of_le heq (by exact_mod_cast hen)
  have houtside : (0 : ℚ) ≤ 1 / (n : ℚ) := le_of_lt (one_div_pos.mpr hnq)
  unfold conditioningTVFromCounts
  rw [abs_of_nonpos (sub_nonpos.mpr hratio), abs_of_nonneg houtside]
  rw [Nat.cast_sub hen]
  field_simp
  ring

theorem solution (N r : Nat) (hr : r ≤ N) :
    B66P0205.totalVariation (B66P0205.withReplacementMass N r) (B66P0205.withoutReplacementMass N r) =
    1 - (N.descFactorial r : ℚ) / (N^r : Nat) := by
  classical
  let E := distinct N r
  let n := Fintype.card (OrderedDraws N r)
  let e := E.card
  have hn : n = N^r := by simp [n,OrderedDraws,Fintype.card_fun]
  have he : e = N.descFactorial r := count_injective N r
  have hpos : 0 < e := Finset.card_pos.mpr ⟨(Fin.castLEEmb hr).toFun,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fin.castLEEmb hr).injective⟩⟩
  have hle : e ≤ n := Finset.card_le_univ E
  have hcomp : Eᶜ.card = n-e := Finset.card_compl E
  have hsum : totalVariation (withReplacementMass N r) (withoutReplacementMass N r) = conditioningTVFromCounts n e := by
    unfold totalVariation conditioningTVFromCounts
    congr 1
    rw [← Finset.sum_add_sum_compl E]
    have hin : ∀ x ∈ E, |withReplacementMass N r x - withoutReplacementMass N r x| = |1/(n:ℚ)-1/(e:ℚ)| := by
      intro x hx; change |1/(n:ℚ) - (if x ∈ E then 1/(e:ℚ) else 0)| = _; rw [if_pos hx]
    have hout : ∀ x ∈ Eᶜ, |withReplacementMass N r x - withoutReplacementMass N r x| = |1/(n:ℚ)| := by
      intro x hx; change |1/(n:ℚ) - (if x ∈ E then 1/(e:ℚ) else 0)| = _; rw [if_neg (Finset.mem_compl.mp hx),sub_zero]
    rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout]; simp [hcomp,e,nsmul_eq_mul]
  rw [hsum,conditioningTVFromCounts_eq_omitted_mass _ _ hpos hle,he,hn]
