-- Prove2me | solution 1 for HKOT23.BHH.finite_probability_integer_frequencies
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:10:27.089856+00:00
-- url     : https://prove2.me/submissions/303d51b4-25f6-4e3a-80e8-6ffbff190b71

import Mathlib
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {I : Type*} [Fintype I] [Nonempty I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1) (K : ℕ) :
    ∃ counts : I → ℕ, (∑ i, counts i)=K ∧
      (∑ i, |(K:ℝ)*w i-(counts i:ℝ)|) ≤ 2*(Fintype.card I:ℝ) := by
  classical
  let q := fun i => ⌊(K:ℝ)*w i⌋₊
  have hq (i : I) : (q i:ℝ) ≤ (K:ℝ)*w i := Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hw i))
  have hqerr (i : I) : (K:ℝ)*w i-(q i:ℝ) ≤ 1 := by
    have h := Nat.lt_floor_add_one ((K:ℝ)*w i)
    dsimp only [q]
    linarith
  have hqsumR : (∑ i, (q i:ℝ)) ≤ (K:ℝ) := by
    calc
      _ ≤ ∑ i, (K:ℝ)*w i := Finset.sum_le_sum (fun i _ => hq i)
      _ = _ := by rw [← Finset.mul_sum,hsum,mul_one]
  have hqsum : (∑ i, q i) ≤ K := by exact_mod_cast hqsumR
  let deficit := K-∑ i, q i
  have hdR : (deficit:ℝ)=(K:ℝ)-∑ i, (q i:ℝ) := by
    rw [show deficit=K-∑ i,q i from rfl,Nat.cast_sub hqsum,Nat.cast_sum]
  have hbase : (∑ i, ((K:ℝ)*w i-(q i:ℝ))) ≤ (Fintype.card I:ℝ) := by
    calc
      _ ≤ ∑ _i : I, (1:ℝ) := Finset.sum_le_sum (fun i _ => hqerr i)
      _ = _ := by simp
  have hbaseEq : (∑ i, ((K:ℝ)*w i-(q i:ℝ)))=(deficit:ℝ) := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum,mul_one,hdR]
  have hdBound : (deficit:ℝ) ≤ (Fintype.card I:ℝ) := by rwa [hbaseEq] at hbase
  let i0 : I := Classical.choice inferInstance
  let counts := fun i => q i+if i=i0 then deficit else 0
  have hdeltaSum : (∑ i : I, if i=i0 then deficit else 0)=deficit := by simp
  have hcounts : (∑ i, counts i)=K := by
    dsimp only [counts]
    rw [Finset.sum_add_distrib,hdeltaSum]
    dsimp only [deficit]
    omega
  refine ⟨counts,hcounts,?_⟩
  have herr (i : I) : |(K:ℝ)*w i-(counts i:ℝ)| ≤
      ((K:ℝ)*w i-(q i:ℝ))+(if i=i0 then (deficit:ℝ) else 0) := by
    have hc : (counts i:ℝ)=(q i:ℝ)+(if i=i0 then (deficit:ℝ) else 0) := by
      simp [counts]
    rw [hc,show (K:ℝ)*w i-((q i:ℝ)+(if i=i0 then (deficit:ℝ) else 0))=
      ((K:ℝ)*w i-(q i:ℝ))-(if i=i0 then (deficit:ℝ) else 0) by ring]
    have he := abs_sub ((K:ℝ)*w i-(q i:ℝ)) (if i=i0 then (deficit:ℝ) else 0)
    simpa only [abs_of_nonneg (sub_nonneg.mpr (hq i)),
      abs_of_nonneg (by positivity : 0 ≤ (if i=i0 then (deficit:ℝ) else 0))] using he
  calc
    _ ≤ ∑ i, (((K:ℝ)*w i-(q i:ℝ))+(if i=i0 then (deficit:ℝ) else 0)) :=
      Finset.sum_le_sum (fun i _ => herr i)
    _ = 2*(deficit:ℝ) := by rw [Finset.sum_add_distrib,hbaseEq]; simp; ring
    _ ≤ _ := by linarith
