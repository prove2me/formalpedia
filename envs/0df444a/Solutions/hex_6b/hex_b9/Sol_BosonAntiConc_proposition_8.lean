-- Prove2me | solution 1 for BosonAntiConc.proposition_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:29:25.035538+00:00
-- url     : https://prove2.me/submissions/d542b824-3a28-4ad0-908b-0eae1bf591e3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special
import Theorems.hex_6c.hex_af.Thm_BosonAntiConc_proposition_6
import Theorems.hex_7b.hex_96.Thm_BosonAntiConc_proposition_7
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace P8W312

variable {m : ℕ}

/-- shifted configuration `T + e_t` -/
def up {n : ℕ} (T : Cfg m n) (t : Fin m) : Cfg m (n+1) :=
  ⟨(T : Fin m → ℕ) + Pi.single t 1, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    simp [Finset.sum_add_distrib, hT]⟩

lemma coe_up {n : ℕ} (T : Cfg m n) (t : Fin m) :
    ((up T t : Cfg m (n+1)) : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single t 1 := rfl

/-- shifted configuration `T - e_s` -/
def down {n : ℕ} (T : Cfg m (n+1)) (s : Fin m) (hs : 1 ≤ (T : Fin m → ℕ) s) : Cfg m n :=
  ⟨(T : Fin m → ℕ) - Pi.single s 1, by
    rw [Finset.Nat.mem_antidiagonalTuple]
    have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    have h : (T : Fin m → ℕ) = ((T : Fin m → ℕ) - Pi.single s 1) + Pi.single s 1 := by
      ext j
      by_cases hj : j = s
      · subst hj; simp; omega
      · simp [hj]
    rw [h] at hT
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hT
    simp at hT
    omega⟩

lemma coe_down {n : ℕ} (T : Cfg m (n+1)) (s : Fin m) (hs : 1 ≤ (T : Fin m → ℕ) s) :
    ((down T s hs : Cfg m n) : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 := rfl

lemma annih_star {n : ℕ} (s : Fin m) (T : Cfg m n) (S : Cfg m (n+1)) :
    star (annih m n s T S) = annih m n s T S := by
  unfold annih
  split_ifs <;> simp

/-- entries of `a_t a_s†` -/
lemma LHS_entry {n : ℕ} (s t : Fin m) (T T' : Cfg m n) :
    (annih m n t * (annih m n s)ᴴ) T T' =
      ((Real.sqrt (((T : Fin m → ℕ) t : ℝ) + 1) : ℝ) : ℂ) *
        (if (T : Fin m → ℕ) + Pi.single t 1 = (T' : Fin m → ℕ) + Pi.single s 1 then
          ((Real.sqrt ((((T : Fin m → ℕ) + Pi.single t 1 : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) else 0) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (up T t)]
  · simp only [Matrix.conjTranspose_apply, annih_star]
    simp only [annih, coe_up, if_true]
    congr 3
    simp
  · intro S hS
    have : (S : Fin m → ℕ) ≠ (T : Fin m → ℕ) + Pi.single t 1 := by
      intro h
      apply hS
      exact Subtype.ext h
    simp [annih, this]

/-- entries of `b_s† b_t` -/
lemma RHS_entry {n : ℕ} (s t : Fin m) (T T' : Cfg m (n+1)) :
    ((annih m n s)ᴴ * annih m n t) T T' =
      if 1 ≤ (T : Fin m → ℕ) s then
        ((Real.sqrt (((T : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) *
          (if (T' : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 + Pi.single t 1 then
            ((Real.sqrt (((T' : Fin m → ℕ) t : ℕ) : ℝ) : ℝ) : ℂ) else 0)
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hTs : 1 ≤ (T : Fin m → ℕ) s
  · rw [if_pos hTs, Fintype.sum_eq_single (down T s hTs)]
    · simp only [Matrix.conjTranspose_apply, annih_star]
      unfold annih
      have hTT : (T : Fin m → ℕ) = ((down T s hTs : Cfg m n) : Fin m → ℕ) + Pi.single s 1 := by
        rw [coe_down]
        ext j
        by_cases hj : j = s
        · subst hj; simp; omega
        · simp [hj]
      rw [if_pos hTT]
      have hc : ((T' : Fin m → ℕ) = ((down T s hTs : Cfg m n) : Fin m → ℕ) + Pi.single t 1) ↔
          ((T' : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 + Pi.single t 1) := by
        rw [coe_down]
      by_cases h2 : (T' : Fin m → ℕ) = (T : Fin m → ℕ) - Pi.single s 1 + Pi.single t 1
      · rw [if_pos (hc.mpr h2), if_pos h2]
      · rw [if_neg (mt hc.mp h2), if_neg h2]
    · intro U hU
      have hne : (T : Fin m → ℕ) ≠ (U : Fin m → ℕ) + Pi.single s 1 := by
        intro h
        apply hU
        apply Subtype.ext
        rw [coe_down, h]
        ext j
        simp
      simp only [Matrix.conjTranspose_apply, annih_star]
      simp [annih, hne]
  · rw [if_neg hTs]
    apply Finset.sum_eq_zero
    intro U _
    have hne : (T : Fin m → ℕ) ≠ (U : Fin m → ℕ) + Pi.single s 1 := by
      intro h
      apply hTs
      rw [h]
      simp
    simp only [Matrix.conjTranspose_apply, annih_star]
    simp [annih, hne]

lemma cond_iff (T T' : Fin m → ℕ) (s t : Fin m) (hst : s ≠ t) (hT : 1 ≤ T s) :
    T + Pi.single t 1 = T' + Pi.single s 1 ↔ T' = T - Pi.single s 1 + Pi.single t 1 := by
  constructor
  · intro h
    ext j
    have := congrFun h j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] at this ⊢
    split_ifs at this ⊢ <;> subst_vars <;> omega
  · intro h
    ext j
    rw [h]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> subst_vars <;> omega

lemma scalar_identity (T T' : Fin m → ℕ) (s t : Fin m) :
    ((Real.sqrt ((T t : ℝ) + 1) : ℝ) : ℂ) *
        (if T + Pi.single t 1 = T' + Pi.single s 1 then
          ((Real.sqrt (((T + Pi.single t 1 : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) else 0) =
      (if 1 ≤ T s then
        ((Real.sqrt ((T s : ℕ) : ℝ) : ℝ) : ℂ) *
          (if T' = T - Pi.single s 1 + Pi.single t 1 then
            ((Real.sqrt ((T' t : ℕ) : ℝ) : ℝ) : ℂ) else 0)
      else 0) + (if s = t ∧ T = T' then 1 else 0) := by
  have e2 : ∀ a : ℕ, ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * ((Real.sqrt (a : ℝ) : ℝ) : ℂ) = (a : ℂ) := by
    intro a
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  by_cases hst : s = t
  · subst hst
    by_cases hTT : T = T'
    · subst hTT
      simp only [if_true, and_self, Pi.add_apply, Pi.single_eq_same]
      have e1 : ((Real.sqrt ((T s : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((T s + 1 : ℕ) : ℝ) : ℝ) : ℂ)
          = ((T s : ℕ) : ℂ) + 1 := by
        have := e2 (T s + 1)
        push_cast at this ⊢
        exact this
      rw [e1]
      by_cases hT : 1 ≤ T s
      · have hTT : T = T - Pi.single s 1 + Pi.single s 1 := by
          ext j
          by_cases hj : j = s
          · subst hj; simp; omega
          · simp [hj]
        rw [if_pos hT, if_pos hTT, e2]
      · rw [if_neg hT]
        have : T s = 0 := by omega
        rw [this]
        simp
    · have h1 : T + Pi.single s 1 ≠ T' + Pi.single s 1 := fun h => hTT (add_right_cancel h)
      rw [if_neg h1, if_neg (show ¬ (s = s ∧ T = T') by tauto), mul_zero, add_zero]
      by_cases hT : 1 ≤ T s
      · have h2 : T' ≠ T - Pi.single s 1 + Pi.single s 1 := by
          intro h
          apply hTT
          rw [h]
          ext j
          by_cases hj : j = s
          · subst hj; simp; omega
          · simp [hj]
        rw [if_pos hT, if_neg h2, mul_zero]
      · rw [if_neg hT]
  · rw [if_neg (show ¬ (s = t ∧ T = T') by tauto), add_zero]
    have hTs : (T + Pi.single t 1 : Fin m → ℕ) s = T s := by
      simp [hst]
    rw [hTs]
    by_cases hT : 1 ≤ T s
    · rw [if_pos hT]
      by_cases hc : T' = T - Pi.single s 1 + Pi.single t 1
      · rw [if_pos ((cond_iff T T' s t hst hT).mpr hc), if_pos hc]
        have hT't : T' t = T t + 1 := by
          rw [hc]
          simp [Ne.symm hst]
        rw [hT't]
        push_cast
        ring
      · rw [if_neg (fun h => hc ((cond_iff T T' s t hst hT).mp h)), if_neg hc]
        simp
    · rw [if_neg hT]
      have : T s = 0 := by omega
      rw [this]
      simp

lemma CCR (n : ℕ) (s t : Fin m) :
    annih m (n+1) t * (annih m (n+1) s)ᴴ =
      (annih m n s)ᴴ * annih m n t + (if s = t then (1 : Op m (n+1)) else 0) := by
  ext T T'
  rw [Matrix.add_apply, LHS_entry, RHS_entry]
  have h1 : (if s = t then (1 : Op m (n+1)) else 0) T T' =
      if s = t ∧ (T : Fin m → ℕ) = T' then 1 else 0 := by
    by_cases hst : s = t
    · by_cases hTT : T = T'
      · subst hTT; simp [hst]
      · have : (T : Fin m → ℕ) ≠ T' := fun h => hTT (Subtype.ext h)
        simp [hst, hTT, this]
    · simp [hst]
  rw [h1]
  exact scalar_identity _ _ s t

lemma CCR0 (s t : Fin m) :
    annih m 0 t * (annih m 0 s)ᴴ = (if s = t then (1 : Op m 0) else 0) := by
  ext T T'
  rw [LHS_entry]
  have hT0 : ∀ (U : Cfg m 0) j, (U : Fin m → ℕ) j = 0 := by
    intro U j
    have hU := Finset.Nat.mem_antidiagonalTuple.mp U.2
    exact (Finset.sum_eq_zero_iff.mp hU) j (Finset.mem_univ j)
  have hTT : T = T' := Subtype.ext (funext fun j => by rw [hT0 T j, hT0 T' j])
  have h := scalar_identity (T : Fin m → ℕ) (T' : Fin m → ℕ) s t
  rw [if_neg (show ¬ (1 ≤ (T : Fin m → ℕ) s) by rw [hT0 T s]; omega), zero_add] at h
  rw [h]
  subst hTT
  by_cases hst : s = t
  · simp [hst]
  · simp [hst]

lemma NUM (n : ℕ) :
    ∑ s : Fin m, (annih m n s)ᴴ * annih m n s = ((n+1 : ℕ) : ℂ) • (1 : Op m (n+1)) := by
  ext S S'
  rw [Matrix.sum_apply]
  simp only [RHS_entry]
  rw [Matrix.smul_apply, Matrix.one_apply]
  have e2 : ∀ a : ℕ, ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * ((Real.sqrt (a : ℝ) : ℝ) : ℂ) = (a : ℂ) := by
    intro a
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    simp
  have hterm : ∀ s, (if 1 ≤ (S : Fin m → ℕ) s then
        ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) *
          (if (S' : Fin m → ℕ) = (S : Fin m → ℕ) - Pi.single s 1 + Pi.single s 1 then
            ((Real.sqrt (((S' : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) else 0)
      else 0) = if S = S' then (((S : Fin m → ℕ) s : ℕ) : ℂ) else 0 := by
    intro s
    by_cases hS : 1 ≤ (S : Fin m → ℕ) s
    · have hSS : (S : Fin m → ℕ) - Pi.single s 1 + Pi.single s 1 = (S : Fin m → ℕ) := by
        ext j
        by_cases hj : j = s
        · subst hj; simp; omega
        · simp [hj]
      rw [if_pos hS, hSS]
      by_cases hc : (S' : Fin m → ℕ) = (S : Fin m → ℕ)
      · have hc' : S = S' := (Subtype.ext hc).symm
        rw [if_pos hc, if_pos hc', hc, e2]
      · have hc' : ¬ S = S' := fun h => hc (by rw [h])
        rw [if_neg hc, if_neg hc', mul_zero]
    · rw [if_neg hS]
      have : (S : Fin m → ℕ) s = 0 := by omega
      rw [this]
      simp
  simp only [hterm]
  by_cases hSS : S = S'
  · simp only [hSS, if_true, smul_eq_mul, mul_one]
    have hS := Finset.Nat.mem_antidiagonalTuple.mp S'.2
    rw [← Nat.cast_sum, hS]
  · simp [hSS]


lemma sector_zero (Y : Op m 0) :
    lowerMap m 0 (raiseMap m 0 Y) = (m : ℂ) • Y := by
  simp only [lowerMap, raiseMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ t, annih m 0 t * (∑ s, (annih m 0 s)ᴴ * Y * annih m 0 s) * (annih m 0 t)ᴴ
      = ∑ s, (annih m 0 t * (annih m 0 s)ᴴ) * Y * (annih m 0 s * (annih m 0 t)ᴴ) := by
    intro t
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Matrix.mul_assoc]
  simp only [h1, CCR0]
  have h2 : ∀ s t : Fin m, (if s = t then (1 : Op m 0) else 0) * Y * (if t = s then (1 : Op m 0) else 0)
      = if s = t then Y else 0 := by
    intro s t
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst, Ne.symm hst]
  simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]

lemma sector_succ (k : ℕ) (Y : Op m (k+1)) :
    lowerMap m (k+1) (raiseMap m (k+1) Y) - raiseMap m k (lowerMap m k Y) =
      ((2 * (k+1) + m : ℕ) : ℂ) • Y := by
  simp only [lowerMap, raiseMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hL : ∀ t, annih m (k+1) t * (∑ s, (annih m (k+1) s)ᴴ * Y * annih m (k+1) s) *
      (annih m (k+1) t)ᴴ = ∑ s, (annih m (k+1) t * (annih m (k+1) s)ᴴ) * Y *
        (annih m (k+1) s * (annih m (k+1) t)ᴴ) := by
    intro t
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [Matrix.mul_assoc]
  have hR : ∀ s, (annih m k s)ᴴ * (∑ t, annih m k t * Y * (annih m k t)ᴴ) * annih m k s
      = ∑ t, ((annih m k s)ᴴ * annih m k t) * Y * ((annih m k t)ᴴ * annih m k s) := by
    intro s
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [Matrix.mul_assoc]
  simp only [hL, hR, CCR]
  have hexp : ∀ s t : Fin m,
      ((annih m k s)ᴴ * annih m k t + (if s = t then (1 : Op m (k+1)) else 0)) * Y *
        ((annih m k t)ᴴ * annih m k s + (if t = s then (1 : Op m (k+1)) else 0)) =
      ((annih m k s)ᴴ * annih m k t) * Y * ((annih m k t)ᴴ * annih m k s) +
        ((if t = s then (annih m k s)ᴴ * annih m k t * Y else 0) +
         ((if s = t then Y * ((annih m k t)ᴴ * annih m k s) else 0) +
          (if s = t then Y else 0))) := by
    intro s t
    by_cases hst : s = t
    · subst hst
      simp only [if_true, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    · simp only [hst, Ne.symm hst, if_false, add_zero]
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun t s => (annih m k s)ᴴ * annih m k t * Y *
    ((annih m k t)ᴴ * annih m k s))]
  have hN := NUM (m := m) k
  have h3 : ∑ t : Fin m, (annih m k t)ᴴ * annih m k t * Y = ((k+1 : ℕ) : ℂ) • Y := by
    rw [← Matrix.sum_mul, hN, Matrix.smul_mul, Matrix.one_mul]
  have h4 : ∑ t : Fin m, Y * ((annih m k t)ᴴ * annih m k t) = ((k+1 : ℕ) : ℂ) • Y := by
    rw [← Matrix.mul_sum, hN, Matrix.mul_smul, Matrix.mul_one]
  rw [h3, h4]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [add_sub_cancel_left]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul, ← add_smul]
  congr 1
  push_cast
  ring


lemma Rop_lof (n : ℕ) (Y : Op m n) :
    Rop m (DirectSum.lof ℂ ℕ (fun n => Op m n) n Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) (n+1) (raiseMap m n Y) := by
  unfold Rop
  rw [DirectSum.toModule_lof]
  rfl

lemma Lop_lof_succ (k : ℕ) (Y : Op m (k+1)) :
    Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) (k+1) Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) k (lowerMap m k Y) := by
  unfold Lop
  rw [DirectSum.toModule_lof]
  rfl

lemma Lop_lof_zero (Y : Op m 0) :
    Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) 0 Y) = 0 := by
  unfold Lop
  rw [DirectSum.toModule_lof]
  rfl

lemma Hop_lof (n : ℕ) (Y : Op m n) :
    Hop m (DirectSum.lof ℂ ℕ (fun n => Op m n) n Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) n (((2 * n + m : ℕ) : ℂ) • Y) := by
  unfold Hop
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Rop_lof, Lop_lof_succ]
  cases n with
  | zero =>
    rw [Lop_lof_zero, map_zero, sub_zero, sector_zero]
    congr 2
    simp
  | succ k =>
    rw [Lop_lof_succ, Rop_lof, ← map_sub, sector_succ]


/-! ### The 𝔰𝔩₂ ladder on `𝒲` -/

lemma Rpow_lof (r : ℕ) (Y : Op m r) : ∀ j : ℕ, ∃ Z : Op m (r + j),
    (Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) (r + j) Z := by
  intro j
  induction j with
  | zero => exact ⟨Y, by simp⟩
  | succ j ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨raiseMap m (r + j) Z, ?_⟩
    rw [pow_succ', Module.End.mul_apply, hZ, Rop_lof]
    rfl

lemma Hop_Rpow (r : ℕ) (Y : Op m r) (j : ℕ) :
    Hop m ((Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) =
      (((2 * (r + j) + m : ℕ) : ℂ)) • (Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  obtain ⟨Z, hZ⟩ := Rpow_lof r Y j
  rw [hZ, Hop_lof, map_smul]

lemma L_of_R (w : OpSpace m) : Lop m (Rop m w) = Hop m w + Rop m (Lop m w) := by
  unfold Hop
  simp only [LinearMap.sub_apply, Module.End.mul_apply]
  abel

/-- `L R^{j+1} X = (j+1)(m+2r+j) R^j X` for `X ∈ W_r` with `L X = 0`. -/
lemma ladder (r : ℕ) (Y : Op m r) (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) :
    ∀ j : ℕ, Lop m ((Rop m ^ (j + 1)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) =
      ((((j + 1) * (m + 2 * r + j) : ℕ) : ℂ)) •
        (Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  intro j
  induction j with
  | zero =>
    rw [pow_one, L_of_R, hL, map_zero, add_zero, pow_zero, Module.End.one_apply]
    have := Hop_Rpow r Y 0
    rw [pow_zero, Module.End.one_apply] at this
    rw [this]
    congr 2
    ring
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, L_of_R, ih, map_smul, Hop_Rpow,
      ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

lemma of_component (i k : ℕ) (Z : Op m i) (h : i = k) :
    DirectSum.of (fun n => Op m n) k
        (DirectSum.component ℂ ℕ (fun n => Op m n) k (DirectSum.lof ℂ ℕ (fun n => Op m n) i Z)) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) i Z := by
  subst h
  rw [DirectSum.component.lof_self]
  rfl

lemma of_raiseFrom (r k : ℕ) (hrk : r ≤ k) (Y : Op m r) :
    DirectSum.of (fun n => Op m n) k (raiseFrom m r k Y) =
      (Rop m ^ (k - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  obtain ⟨Z, hZ⟩ := Rpow_lof r Y (k - r)
  have h1 : raiseFrom m r k Y = DirectSum.component ℂ ℕ (fun n => Op m n) k
      ((Rop m ^ (k - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) := rfl
  rw [h1, hZ, of_component (r + (k - r)) k Z (by omega)]

lemma raiseFrom_self (r : ℕ) (Y : Op m r) : raiseFrom m r r Y = Y := by
  have h1 : raiseFrom m r r Y = DirectSum.component ℂ ℕ (fun n => Op m n) r
      ((Rop m ^ (r - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) := rfl
  rw [h1, Nat.sub_self, pow_zero, Module.End.one_apply, DirectSum.component.lof_self]

end P8W312

open P8W312 in
/-- **Proposition 8** (eigenvalues of `L ∘ R` and `R ∘ L` on the irreducible components). -/
theorem solution (m : ℕ) (hm : 2 ≤ m) (r k : ℕ) (hrk : r ≤ k) (X : Op m k)
    (hX : X ∈ lam m k r) :
    (Lop m * Rop m) (DirectSum.of (fun n => Op m n) k X) =
      DirectSum.of (fun n => Op m n) k
        ((((k : ℂ) - r + 1) * ((m : ℂ) + r + k)) • X) ∧
    (Rop m * Lop m) (DirectSum.of (fun n => Op m n) k X) =
      DirectSum.of (fun n => Op m n) k
        ((((k : ℂ) - r) * ((m : ℂ) + r + k - 1)) • X) := by
  obtain ⟨h6, _⟩ := BosonAntiConc.proposition_6 m hm
  obtain ⟨_, h7⟩ := BosonAntiConc.proposition_7 m hm
  have hY : ∃ Y ∈ lam m r r, X = raiseFrom m r k Y := by
    rcases lt_or_eq_of_le hrk with hlt | heq
    · rw [h7 r k hlt] at hX
      obtain ⟨Y, hY, hXY⟩ := hX
      exact ⟨Y, hY, hXY.symm⟩
    · subst heq
      exact ⟨X, hX, (raiseFrom_self r X).symm⟩
  obtain ⟨Y, hYmem, rfl⟩ := hY
  have hL0 : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0 := by
    cases r with
    | zero => exact Lop_lof_zero Y
    | succ r' =>
      rw [Lop_lof_succ]
      have hk : Y ∈ LinearMap.ker (lowerMap m r') := by rw [h6 r']; exact hYmem
      rw [LinearMap.mem_ker.mp hk, map_zero]
  have hof := of_raiseFrom r k hrk Y
  have hs : ∀ (c : ℂ) (Z : Op m k), DirectSum.of (fun n => Op m n) k (c • Z) =
      c • DirectSum.of (fun n => Op m n) k Z :=
    fun c Z => (DirectSum.lof ℂ ℕ (fun n => Op m n) k).map_smul c Z
  have hpow : ∀ j : ℕ, Rop m ((Rop m ^ j) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) =
      (Rop m ^ (j + 1)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
    intro j; rw [pow_succ', Module.End.mul_apply]
  constructor
  · show Lop m (Rop m (DirectSum.of (fun n => Op m n) k (raiseFrom m r k Y))) = _
    rw [hof, hpow, ladder r Y hL0 (k - r), hs, hof]
    congr 1
    push_cast [Nat.cast_sub hrk]
    ring
  · show Rop m (Lop m (DirectSum.of (fun n => Op m n) k (raiseFrom m r k Y))) = _
    rw [hof, hs, hof]
    rcases Nat.eq_or_lt_of_le hrk with heq | hlt
    · subst heq
      rw [Nat.sub_self, pow_zero, Module.End.one_apply, hL0, map_zero]
      simp
    · obtain ⟨j, hj⟩ : ∃ j, k - r = j + 1 := ⟨k - r - 1, by omega⟩
      rw [hj, ladder r Y hL0 j, map_smul, hpow]
      congr 1
      have hk : (k : ℂ) = (r : ℂ) + j + 1 := by
        have : k = r + j + 1 := by omega
        rw [this]; push_cast; ring
      rw [hk]
      push_cast
      ring
