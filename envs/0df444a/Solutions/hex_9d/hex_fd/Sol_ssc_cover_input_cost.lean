-- Prove2me | solution 1 for ssc_cover_input_cost
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:32.149049+00:00
-- url     : https://prove2.me/submissions/06f16744-3315-4e9f-81cf-08b23b0bad74

import Definitions.hex_69.hex_63.Def_SscTensor
import Theorems.hex_f4.hex_d4.Thm_ssc_csp_absorbs_polynomial
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
private theorem sizeCode {n m k : ℕ} (sets : Fin m → Finset (Fin n)) (distinct : Function.Injective sets)
    (small : ∀ i, (sets i).card≤k) : m≤(n+1)^k := by
  classical
  let key := fun (i : Fin m) (j : Fin k) => ((sets i).sort (·≤·))[j.val]?
  have read (i : Fin m) (u : Fin n) : u ∈ sets i ↔ ∃ j : Fin k, key i j=some u := by
    rw [← Finset.mem_sort (·≤·)]
    constructor
    · intro h
      obtain ⟨v,hv,eq⟩ := List.mem_iff_getElem.mp h
      have fit : v<k := lt_of_lt_of_le (by simpa using hv) (small i)
      exact ⟨⟨v,fit⟩,List.getElem?_eq_some_iff.mpr ⟨hv,eq⟩⟩
    · rintro ⟨v,hv⟩
      obtain ⟨bound,eq⟩ := List.getElem?_eq_some_iff.mp hv
      exact List.mem_iff_getElem.mpr ⟨v.val,bound,eq⟩
  have inj : Function.Injective key := by
    intro i j eq
    apply distinct
    ext u
    rw [read i,read j,eq]
  simpa using Fintype.card_le_of_injective key inj

theorem solution {n m k : ℕ} (hn : 2≤n) (hk : 0<k) (sets : Fin m → Finset (Fin n))
    (distinct : Function.Injective sets) (small : ∀ i, (sets i).card≤k) (d : ℕ)
    (range : Ssc.epsilon k n ≤ 1/3) :
    m≤(n+1)^k ∧
      ((((Ssc.encodeCover k sets).length+2:ℕ):ℝ)^d) ≤
        (2:ℝ)^((160*(d:ℝ))*Ssc.coverExponent k n) := by
  have count := sizeCode sets distinct small
  refine ⟨count,?_⟩
  let B := n+2
  let z := B^k
  have one : 1≤z := Nat.one_le_pow k B (by dsimp [B]; omega)
  have mb : m≤z := count.trans (Nat.pow_le_pow_left (by dsimp [B]; omega) _)
  have kb : k≤z := (show k < 2^k from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by dsimp [B];omega) _)
  have length : (Ssc.encodeCover k sets).length+2 = n+m+k+5+m*n := by
    simp [Ssc.encodeCover,Ssc.unary,List.length_flatMap,List.sum_replicate]
    omega
  have bound : (Ssc.encodeCover k sets).length+2 ≤ (n+2)^(k+4) := by
    rw [length,pow_add]
    change n+m+k+5+m*n ≤ z*(n+2)^4
    calc
      _ ≤ n+z+z+5+z*n := by gcongr
      _ ≤ _ := by
        have scalar : 2*n+7≤(n+2)^4 := by
          calc
            _ ≤ n^4 + 8*n^3 + 24*n^2 + 32*n + 16 := by omega
            _ = _ := by ring
        nlinarith only [Nat.mul_le_mul_left z scalar, Nat.mul_le_mul_right (n+5) one]
  let e := Ssc.epsilon k n
  have n2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn1 : (1:ℝ)<n := by linarith
  have logPos : 0<Real.logb 2 (n:ℝ) := Real.logb_pos (by norm_num) hn1
  have ep : 0<e := div_pos (by exact_mod_cast hk) (Real.sqrt_pos.mpr logPos)
  have two : (2:ℝ)≤1/e := (le_div_iff₀ ep).mpr (by change e ≤ 1/3 at range; linarith)
  have logarithm : 1≤Real.logb 2 (1/e) := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) two
  have rate : (k:ℝ)*Ssc.cspExponent n ≤ Ssc.coverExponent k n := by
    have nonneg : 0≤e*(n:ℝ) := by positivity
    have v := mul_le_mul_of_nonneg_right logarithm nonneg
    change _ ≤ e*Real.logb 2 (1/e)*n
    unfold Ssc.cspExponent
    calc
      _ = 1*(e*(n:ℝ)) := by dsimp only [e,Ssc.epsilon]; ring
      _ ≤ _ := v
      _ = _ := by ring
  have ratePos : 0≤Ssc.cspExponent n := by unfold Ssc.cspExponent; positivity
  calc
    _ ≤ (((n+2:ℕ):ℝ)^(k+4))^d := by exact_mod_cast Nat.pow_le_pow_left bound d
    _ = (((n+2:ℕ):ℝ)^((k+4)*d)) := (pow_mul ..).symm
    _ ≤ _ := (ssc_csp_absorbs_polynomial n ((k+4)*d) hn).trans (by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have hk' : (1:ℝ)≤k := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_right rate (show 0≤160*(d:ℝ) by positivity),
        mul_le_mul_of_nonneg_right (show (k:ℝ)+4≤5*k by linarith)
          (show 0≤32*(d:ℝ)*Ssc.cspExponent n by positivity)])
