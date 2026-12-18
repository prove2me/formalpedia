-- Prove2me | solution 1 for BosonAntiConc.theorem_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:39:53.973118+00:00
-- url     : https://prove2.me/submissions/085dfcd2-86de-44b8-817e-d0644a12b89b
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
import Theorems.hex_5f.hex_ce.Thm_BosonAntiConc_proposition_4
import Theorems.hex_a2.hex_69.Thm_BosonAntiConc_proposition_5
import Theorems.hex_e5.hex_e6.Thm_BosonAntiConc_proposition_2
import Theorems.hex_f5.hex_9c.Thm_BosonAntiConc_theorem_5
import Theorems.hex_ff.hex_fa.Thm_BosonAntiConc_lemma_4
import Theorems.hex_1d.hex_2d.Thm_BosonAntiConc_proposition_9
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace T6W312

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


/-! ### Iterated lowering of raised lowest-weight vectors -/

/-- the product of the ladder scalars -/
def cc (m r p i : ℕ) : ℕ := ∏ t ∈ Finset.range i, ((p - t) * (m + 2 * r + p - t - 1))

lemma Lpow_Rpow (r : ℕ) (Y : Op m r) (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) :
    ∀ i p : ℕ, i ≤ p → (Lop m ^ i) ((Rop m ^ p) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) =
      ((cc m r p i : ℕ) : ℂ) • (Rop m ^ (p - i)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) := by
  intro i
  induction i with
  | zero => intro p _; simp [cc]
  | succ i ih =>
    intro p hp
    rw [pow_succ', Module.End.mul_apply, ih p (by omega), map_smul]
    obtain ⟨q, hq⟩ : ∃ q, p - i = q + 1 := ⟨p - i - 1, by omega⟩
    rw [hq, ladder r Y hL q, smul_smul]
    have hq' : p - (i + 1) = q := by omega
    rw [hq']
    congr 1
    unfold cc
    rw [Finset.prod_range_succ]
    push_cast
    have e1 : ((p - i : ℕ) : ℂ) = (q : ℂ) + 1 := by rw [hq]; push_cast; ring
    have e2 : ((m + 2 * r + p - i - 1 : ℕ) : ℂ) = (m : ℂ) + 2 * r + q := by
      have : m + 2 * r + p - i - 1 = m + 2 * r + q := by omega
      rw [this]; push_cast; ring
    rw [e1, e2]

lemma Lpow_Rpow_zero (r : ℕ) (Y : Op m r)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) (p : ℕ) :
    ∀ d : ℕ, (Lop m ^ (p + 1 + d)) ((Rop m ^ p) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) = 0 := by
  intro d
  induction d with
  | zero =>
    rw [add_zero, pow_succ', Module.End.mul_apply, Lpow_Rpow r Y hL p p le_rfl, map_smul,
      Nat.sub_self, pow_zero, Module.End.one_apply, hL, smul_zero]
  | succ d ih =>
    rw [show p + 1 + (d + 1) = (p + 1 + d) + 1 by omega, pow_succ', Module.End.mul_apply, ih,
      map_zero]

lemma of_injective_k (k : ℕ) (A B : Op m k)
    (h : DirectSum.of (fun n => Op m n) k A = DirectSum.of (fun n => Op m n) k B) : A = B :=
  DirectSum.of_injective k h

lemma raiseFrom_succ (r k : ℕ) (hrk : r ≤ k) (Y : Op m r) :
    raiseFrom m r (k + 1) Y = raiseMap m k (raiseFrom m r k Y) := by
  apply of_injective_k
  have h1 := of_raiseFrom r (k + 1) (by omega) Y
  have h2 := of_raiseFrom r k hrk Y
  have h3 : DirectSum.of (fun n => Op m n) (k + 1) (raiseMap m k (raiseFrom m r k Y)) =
      Rop m (DirectSum.of (fun n => Op m n) k (raiseFrom m r k Y)) := (Rop_lof k _).symm
  rw [h1, h3, h2, ← Module.End.mul_apply, ← pow_succ', show k - r + 1 = k + 1 - r by omega]

/-- every element of `λ_r^{(k)}` is a raised lowest-weight vector -/
lemma lam_raised (hm : 2 ≤ m) (r k : ℕ) (hrk : r ≤ k) (X : Op m k) (hX : X ∈ lam m k r) :
    ∃ Y : Op m r, Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0 ∧ X = raiseFrom m r k Y := by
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
  refine ⟨Y, ?_, rfl⟩
  cases r with
  | zero => exact Lop_lof_zero Y
  | succ r' =>
    rw [Lop_lof_succ]
    have hk : Y ∈ LinearMap.ker (lowerMap m r') := by rw [h6 r']; exact hYmem
    rw [LinearMap.mem_ker.mp hk, map_zero]

lemma raiseLower_raised (r n j : ℕ) (hrn : r ≤ n) (hjn : j ≤ n) (Y : Op m r)
    (hL : Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y) = 0) :
    raiseLower m n j (raiseFrom m r n Y) =
      (if r ≤ j then ((cc m r (n - r) (n - j) : ℕ) : ℂ) else 0) • raiseFrom m r n Y := by
  have hlow : lowerFrom m n j (raiseFrom m r n Y) = DirectSum.component ℂ ℕ (fun n => Op m n) j
      ((Lop m ^ (n - j)) (DirectSum.of (fun n => Op m n) n (raiseFrom m r n Y))) := rfl
  unfold raiseLower
  rw [hlow, of_raiseFrom r n hrn Y]
  by_cases hrj : r ≤ j
  · rw [if_pos hrj, Lpow_Rpow r Y hL (n - j) (n - r) (by omega), map_smul, map_smul]
    have hpj : n - r - (n - j) = j - r := by omega
    rw [hpj]
    congr 1
    obtain ⟨Z, hZ⟩ := Rpow_lof r Y (j - r)
    have h1 : raiseFrom m j n (DirectSum.component ℂ ℕ (fun n => Op m n) j
        ((Rop m ^ (j - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y))) =
        DirectSum.component ℂ ℕ (fun n => Op m n) n ((Rop m ^ (n - j))
          (DirectSum.of (fun n => Op m n) j (DirectSum.component ℂ ℕ (fun n => Op m n) j
            ((Rop m ^ (j - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y))))) := rfl
    rw [h1, hZ, of_component (r + (j - r)) j Z (by omega), ← hZ, ← Module.End.mul_apply,
      ← pow_add, show n - j + (j - r) = n - r by omega]
    have h2 : raiseFrom m r n Y = DirectSum.component ℂ ℕ (fun n => Op m n) n
        ((Rop m ^ (n - r)) (DirectSum.lof ℂ ℕ (fun n => Op m n) r Y)) := rfl
    rw [h2]
  · rw [if_neg hrj, zero_smul]
    have : n - j = (n - r) + 1 + (r - j - 1) := by omega
    rw [this, Lpow_Rpow_zero r Y hL (n - r) (r - j - 1), map_zero, map_zero]

lemma cc_eq_alpha (hm : 1 ≤ m) (r n j : ℕ) (hrj : r ≤ j) (hjn : j ≤ n) :
    ((cc m r (n - r) (n - j) : ℕ) : ℝ) = alpha m n r j := by
  have hc : cc m r (n - r) (n - j) =
      (n - r).descFactorial (n - j) * (m + n + r - 1).descFactorial (n - j) := by
    unfold cc
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [Nat.descFactorial_eq_prod_range]
    · rw [Nat.descFactorial_eq_prod_range]
      apply Finset.prod_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      omega
  unfold alpha
  rw [hc]
  have h1 : (j - r).factorial * (n - r).descFactorial (n - j) = (n - r).factorial := by
    have := Nat.factorial_mul_descFactorial (show n - j ≤ n - r by omega)
    rw [show n - r - (n - j) = j - r by omega] at this
    exact this
  have h2 : (j + m + r - 1).factorial * (m + n + r - 1).descFactorial (n - j) =
      (m + n + r - 1).factorial := by
    have := Nat.factorial_mul_descFactorial (show n - j ≤ m + n + r - 1 by omega)
    rw [show m + n + r - 1 - (n - j) = j + m + r - 1 by omega] at this
    exact this
  rw [← h1, ← h2]
  have hp1 : ((j - r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hp2 : ((j + m + r - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  push_cast
  field_simp

/-! ### Hilbert–Schmidt geometry of the components -/

lemma hsEquiv_apply {n : ℕ} (A : Op m n) (p : Cfg m n × Cfg m n) :
    (hsEquiv m n A) p = A p.1 p.2 := rfl

lemma hs_inner {n : ℕ} (A B : Op m n) :
    inner ℂ (hsEquiv m n A) (hsEquiv m n B) = (Aᴴ * B).trace := by
  rw [PiLp.inner_apply]
  simp only [hsEquiv_apply, RCLike.inner_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro T _
  rw [mul_comm]
  rfl

lemma trace_swap {n : ℕ} (A B : Op m n) : (Aᴴ * B).trace = star ((Bᴴ * A).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

lemma lam_raise_mem (hm : 2 ≤ m) (s k : ℕ) (hsk : s ≤ k) (Y : Op m s) (hY : Y ∈ lam m s s) :
    raiseFrom m s k Y ∈ lam m k s := by
  obtain ⟨_, h7⟩ := BosonAntiConc.proposition_7 m hm
  rcases lt_or_eq_of_le hsk with hlt | heq
  · rw [h7 s k hlt]
    exact Submodule.mem_map_of_mem hY
  · subst heq
    rw [raiseFrom_self]
    exact hY

/-- `X ∈ λ_s^{(k)}` is `R^{k-s} Y` with `Y ∈ λ_s^{(s)}` and `L Y = 0` -/
lemma lam_raised' (hm : 2 ≤ m) (s k : ℕ) (hsk : s ≤ k) (X : Op m k) (hX : X ∈ lam m k s) :
    ∃ Y : Op m s, Y ∈ lam m s s ∧
      Lop m (DirectSum.lof ℂ ℕ (fun n => Op m n) s Y) = 0 ∧ X = raiseFrom m s k Y := by
  obtain ⟨h6, _⟩ := BosonAntiConc.proposition_6 m hm
  obtain ⟨_, h7⟩ := BosonAntiConc.proposition_7 m hm
  have hY : ∃ Y ∈ lam m s s, X = raiseFrom m s k Y := by
    rcases lt_or_eq_of_le hsk with hlt | heq
    · rw [h7 s k hlt] at hX
      obtain ⟨Y, hY, hXY⟩ := hX
      exact ⟨Y, hY, hXY.symm⟩
    · subst heq
      exact ⟨X, hX, (raiseFrom_self s X).symm⟩
  obtain ⟨Y, hYmem, rfl⟩ := hY
  obtain ⟨Y', hL, hXY⟩ := lam_raised hm s k hsk (raiseFrom m s k Y) hX
  refine ⟨Y, hYmem, ?_, rfl⟩
  cases s with
  | zero => exact Lop_lof_zero Y
  | succ s' =>
    rw [Lop_lof_succ]
    have hk : Y ∈ LinearMap.ker (lowerMap m s') := by rw [h6 s']; exact hYmem
    rw [LinearMap.mem_ker.mp hk, map_zero]

/-- `L R` acts as a scalar on `λ_s^{(k)}` -/
lemma LR_scalar (hm : 2 ≤ m) (s k : ℕ) (hsk : s ≤ k) (X : Op m k) (hX : X ∈ lam m k s) :
    ∃ c : ℂ, lowerMap m k (raiseMap m k X) = c • X := by
  obtain ⟨Y, _, hL, rfl⟩ := lam_raised' hm s k hsk X hX
  refine ⟨((((k - s) + 1) * (m + 2 * s + (k - s)) : ℕ) : ℂ), ?_⟩
  apply of_injective_k
  have h1 : DirectSum.of (fun n => Op m n) k (lowerMap m k (raiseMap m k (raiseFrom m s k Y))) =
      Lop m (Rop m (DirectSum.of (fun n => Op m n) k (raiseFrom m s k Y))) := by
    have e := Lop_lof_succ k (raiseMap m k (raiseFrom m s k Y))
    have e2 := Rop_lof k (raiseFrom m s k Y)
    rw [show DirectSum.of (fun n => Op m n) k (raiseFrom m s k Y) =
      DirectSum.lof ℂ ℕ (fun n => Op m n) k (raiseFrom m s k Y) from rfl, e2, e]
    rfl
  have hs : ∀ (c : ℂ) (Z : Op m k), DirectSum.of (fun n => Op m n) k (c • Z) =
      c • DirectSum.of (fun n => Op m n) k Z :=
    fun c Z => (DirectSum.lof ℂ ℕ (fun n => Op m n) k).map_smul c Z
  rw [h1, hs, of_raiseFrom s k hsk Y, ← Module.End.mul_apply (Rop m), ← pow_succ',
    ladder s Y hL (k - s)]

/-- an element of `λ_s^{(n+1)}`, `s ≤ n`, is `R_n` of an element of `λ_s^{(n)}` -/
lemma lam_lower (hm : 2 ≤ m) (s n : ℕ) (hsn : s ≤ n) (X : Op m (n + 1))
    (hX : X ∈ lam m (n + 1) s) : ∃ W ∈ lam m n s, X = raiseMap m n W := by
  obtain ⟨Y, hY, _, rfl⟩ := lam_raised' hm s (n + 1) (by omega) X hX
  exact ⟨raiseFrom m s n Y, lam_raise_mem hm s n hsn Y hY, raiseFrom_succ s n hsn Y⟩

theorem lam_orth (hm : 2 ≤ m) : ∀ n : ℕ, ∀ r r' : ℕ, r ≤ n → r' ≤ n → r ≠ r' →
    ∀ X ∈ lam m n r, ∀ X' ∈ lam m n r', (Xᴴ * X').trace = 0 := by
  obtain ⟨h6, _⟩ := BosonAntiConc.proposition_6 m hm
  intro n
  induction n with
  | zero =>
    intro r r' hr hr' hne
    exact absurd (by omega : r = r') hne
  | succ n ih =>
    intro r r' hr hr' hne X hX X' hX'
    obtain ⟨hperp, _, _, _⟩ := BosonAntiConc.proposition_5 m n
    -- elements of the kernel are orthogonal to the range
    have hkr : ∀ K ∈ LinearMap.ker (lowerMap m n), ∀ W : Op m n,
        ((raiseMap m n W)ᴴ * K).trace = 0 := by
      intro K hK W
      have hmem : hsEquiv m (n + 1) K ∈
          ((LinearMap.range (raiseMap m n)).map (hsEquiv m (n + 1)).toLinearMap)ᗮ := by
        rw [← hperp]
        exact Submodule.mem_map_of_mem hK
      rw [Submodule.mem_orthogonal] at hmem
      have := hmem (hsEquiv m (n + 1) (raiseMap m n W))
        (Submodule.mem_map_of_mem (LinearMap.mem_range_self _ W))
      rwa [hs_inner] at this
    by_cases hr1 : r = n + 1
    · subst hr1
      have hr'n : r' ≤ n := by omega
      have hK : X ∈ LinearMap.ker (lowerMap m n) := by rw [h6 n]; exact hX
      obtain ⟨W', _, rfl⟩ := lam_lower hm r' n hr'n X' hX'
      rw [trace_swap, hkr X hK W', star_zero]
    · by_cases hr1' : r' = n + 1
      · subst hr1'
        have hrn : r ≤ n := by omega
        have hK : X' ∈ LinearMap.ker (lowerMap m n) := by rw [h6 n]; exact hX'
        obtain ⟨W, _, rfl⟩ := lam_lower hm r n hrn X hX
        exact hkr X' hK W
      · have hrn : r ≤ n := by omega
        have hr'n : r' ≤ n := by omega
        obtain ⟨W, hW, rfl⟩ := lam_lower hm r n hrn X hX
        obtain ⟨W', hW', rfl⟩ := lam_lower hm r' n hr'n X' hX'
        obtain ⟨c, hc⟩ := LR_scalar hm r' n hr'n W' hW'
        rw [← BosonAntiConc.proposition_4 m n W (raiseMap m n W'), hc, Matrix.mul_smul,
          Matrix.trace_smul, ih r r' hrn hr'n hne W hW W' hW', smul_zero]

theorem lam_span (hm : 2 ≤ m) : ∀ n : ℕ, ∀ X : Op m n, ∃ f : ℕ → Op m n,
    (∀ r ≤ n, f r ∈ lam m n r) ∧ X = ∑ r ∈ Finset.range (n + 1), f r := by
  obtain ⟨h6, h60⟩ := BosonAntiConc.proposition_6 m hm
  intro n
  induction n with
  | zero =>
    intro X
    refine ⟨fun _ => X, ?_, by simp⟩
    intro r hr
    have : r = 0 := by omega
    subst this
    rw [h60]
    exact Submodule.mem_top
  | succ n ih =>
    intro X
    obtain ⟨_, hcompl, _, _⟩ := BosonAntiConc.proposition_5 m n
    have hX : X ∈ LinearMap.ker (lowerMap m n) ⊔ LinearMap.range (raiseMap m n) := by
      rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hX
    obtain ⟨W, rfl⟩ := LinearMap.mem_range.mp hz
    obtain ⟨g, hg, hW⟩ := ih W
    refine ⟨fun r => if r = n + 1 then y else raiseMap m n (g r), ?_, ?_⟩
    · intro r hr
      by_cases hr1 : r = n + 1
      · subst hr1
        simp only [if_true]
        rw [← h6 n]
        exact hy
      · simp only [hr1, if_false]
        have hrn : r ≤ n := by omega
        obtain ⟨Y, hY, _, hgr⟩ := lam_raised' hm r n hrn (g r) (hg r hrn)
        rw [hgr, ← raiseFrom_succ r n hrn Y]
        exact lam_raise_mem hm r (n + 1) (by omega) Y hY
    · rw [Finset.sum_range_succ]
      simp only [eq_self_iff_true, if_true]
      rw [← hyz, hW, map_sum, add_comm y]
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      rw [if_neg (by omega)]

/-! ### The projections and Theorem 4 -/

lemma proj_apply {n k : ℕ} (O : Op m n) :
    proj m n k O = (hsEquiv m n).symm
      (((lam m n k).map (hsEquiv m n).toLinearMap).starProjection (hsEquiv m n O)) := rfl

lemma proj_eq (hm : 2 ≤ m) (n j : ℕ) (hjn : j ≤ n) (O : Op m n) (f : ℕ → Op m n)
    (hf : ∀ r ≤ n, f r ∈ lam m n r) (hO : O = ∑ r ∈ Finset.range (n + 1), f r) :
    proj m n j O = f j := by
  rw [proj_apply]
  have hst : ((lam m n j).map (hsEquiv m n).toLinearMap).starProjection (hsEquiv m n O) =
      hsEquiv m n (f j) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact Submodule.mem_map_of_mem (hf j hjn)
    · intro w hw
      obtain ⟨X', hX', rfl⟩ := hw
      have hsplit : O - f j = ∑ r ∈ (Finset.range (n + 1)).erase j, f r := by
        rw [hO, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : j < n + 1)),
          add_sub_cancel_left]
      rw [← map_sub, hsplit]
      change inner ℂ (hsEquiv m n (∑ r ∈ (Finset.range (n + 1)).erase j, f r))
        (hsEquiv m n X') = 0
      rw [hs_inner, Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum]
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_erase, Finset.mem_range] at hr
      exact lam_orth hm n r j (by omega) hjn hr.1 (f r) (hf r (by omega)) X' hX'
  rw [hst, LinearEquiv.symm_apply_apply]

lemma raiseLower_eq (m n j : ℕ) (O : Op m n) :
    raiseLower m n j O = ((raiseFrom m j n) ∘ₗ (lowerFrom m n j)) O := rfl


/-! ### Hermiticity of the components -/

lemma lowerMap_star (n : ℕ) (X : Op m (n + 1)) : (lowerMap m n X)ᴴ = lowerMap m n Xᴴ := by
  change (∑ s : Fin m, annih m n s * X * (annih m n s)ᴴ)ᴴ =
    ∑ s : Fin m, annih m n s * Xᴴ * (annih m n s)ᴴ
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma raiseMap_star (n : ℕ) (X : Op m n) : (raiseMap m n X)ᴴ = raiseMap m n Xᴴ := by
  change (∑ s : Fin m, (annih m n s)ᴴ * X * annih m n s)ᴴ =
    ∑ s : Fin m, (annih m n s)ᴴ * Xᴴ * annih m n s
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma raiseFrom_star (r : ℕ) (Y : Op m r) : ∀ j : ℕ,
    (raiseFrom m r (r + j) Y)ᴴ = raiseFrom m r (r + j) Yᴴ := by
  intro j
  induction j with
  | zero => simp only [Nat.add_zero, raiseFrom_self]
  | succ j ih =>
    rw [show r + (j + 1) = (r + j) + 1 by omega, raiseFrom_succ r (r + j) (by omega),
      raiseFrom_succ r (r + j) (by omega), raiseMap_star, ih]

lemma lam_star_mem (hm : 2 ≤ m) (r n : ℕ) (hrn : r ≤ n) (X : Op m n) (hX : X ∈ lam m n r) :
    Xᴴ ∈ lam m n r := by
  obtain ⟨h6, h60⟩ := BosonAntiConc.proposition_6 m hm
  obtain ⟨Y, hY, _, rfl⟩ := lam_raised' hm r n hrn X hX
  obtain ⟨j, rfl⟩ : ∃ j, n = r + j := ⟨n - r, by omega⟩
  rw [raiseFrom_star]
  apply lam_raise_mem hm r (r + j) (by omega)
  cases r with
  | zero => rw [h60]; exact Submodule.mem_top
  | succ s =>
    rw [← h6 s] at hY ⊢
    rw [LinearMap.mem_ker] at hY ⊢
    rw [← lowerMap_star, hY, Matrix.conjTranspose_zero]

lemma proj_herm (hm : 2 ≤ m) (n j : ℕ) (hjn : j ≤ n) (X : Op m n) (hX : X.IsHermitian) :
    (proj m n j X).IsHermitian := by
  obtain ⟨f, hf, hXf⟩ := lam_span hm n X
  have h1 := proj_eq hm n j hjn X f hf hXf
  have h2 := proj_eq hm n j hjn X (fun r => (f r)ᴴ)
    (fun r hr => lam_star_mem hm r n hr (f r) (hf r hr))
    (by rw [← Matrix.conjTranspose_sum, ← hXf]; exact hX.symm)
  unfold Matrix.IsHermitian
  rw [h1] at h2 ⊢
  first | exact h2 | exact h2.symm

lemma hsNorm_sq_herm {n : ℕ} (Y : Op m n) (hY : Y.IsHermitian) :
    hsNorm m n Y ^ 2 = ((Y ^ 2).trace).re := by
  unfold hsNorm
  rw [← RCLike.re_to_complex, ← @inner_self_eq_norm_sq ℂ, hs_inner, hY.eq, sq]

lemma fockProj_herm {n : ℕ} (R : Cfg m n) : (fockProj R).IsHermitian := by
  ext T S
  simp only [fockProj, Matrix.conjTranspose_apply]
  by_cases h : T = R ∧ S = R
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h, star_one]
  · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h, star_zero]

/-! ### Output probabilities as expectation values, and `|Φ_m^n|` -/

lemma fockProj_mul_left {n : ℕ} (c : Cfg m n) (A : Op m n) (T X : Cfg m n) :
    (fockProj c * A) T X = if T = c then A c X else 0 := by
  rw [Matrix.mul_apply]
  simp only [fockProj, ite_and]
  by_cases hT : T = c
  · simp [hT]
  · simp [hT]

lemma mul_fockProj_right {n : ℕ} (s : Cfg m n) (A : Op m n) (c X : Cfg m n) :
    (A * fockProj s) c X = if X = s then A c s else 0 := by
  rw [Matrix.mul_apply]
  by_cases hX : X = s
  · subst hX
    rw [if_pos rfl, Finset.sum_eq_single X]
    · simp [fockProj]
    · intro b _ hb; simp [fockProj, hb]
    · intro h; exact absurd (Finset.mem_univ X) h
  · rw [if_neg hX]
    apply Finset.sum_eq_zero
    intro y _
    simp [fockProj, hX]

lemma trace_fock_fock {n : ℕ} (c s : Cfg m n) (A B : Op m n) :
    (fockProj c * A * fockProj s * B).trace = A c s * B s c := by
  have hassoc : fockProj c * A * fockProj s * B = fockProj c * (A * fockProj s * B) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace]
  simp only [Matrix.diag, fockProj_mul_left, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.mul_apply]
  simp only [mul_fockProj_right, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma pU_eq_fU (n : ℕ) (h : n ≤ m) (U : Matrix (Fin m) (Fin m) ℂ) (S : Cfg m n) :
    pU m n h U S =
      fU m U (Pi.single n (fockProj (Scf m n h))) (Pi.single n (fockProj S)) := by
  unfold fU pU
  rw [tsum_eq_single n]
  · rw [Pi.single_eq_same, Pi.single_eq_same, trace_fock_fock, Matrix.conjTranspose_apply]
    rw [show star (phi m n U S (Scf m n h)) * phi m n U S (Scf m n h) =
        ((Complex.normSq (phi m n U S (Scf m n h)) : ℝ) : ℂ) by
      rw [Complex.normSq_eq_conj_mul_self]; rfl, Complex.ofReal_re]
  · intro k hk
    rw [Pi.single_eq_of_ne hk, zero_mul, zero_mul, zero_mul, Matrix.trace_zero]

lemma card_Cfg (n : ℕ) : Fintype.card (Cfg m n) = Nat.choose (m + n - 1) n := by
  have e1 : Cfg m n ≃ {P : Fin m → ℕ // ∑ i, P i = n} :=
    Equiv.subtypeEquivRight (fun x => Finset.Nat.mem_antidiagonalTuple)
  rw [Fintype.card_congr (e1.trans (Sym.equivNatSumOfFintype (Fin m) n).symm),
    Sym.card_sym_eq_choose, Fintype.card_fin]
end T6W312
open BosonAntiConc

namespace E72W

/-! ### Pochhammer recurrences -/

lemma poch_succ_right (x : ℝ) (p : ℕ) : poch x (p + 1) = poch x p * (x + p) := by
  unfold poch
  rw [ascPochhammer_succ_eval]

lemma poch_succ_left (x : ℝ) (p : ℕ) : poch x (p + 1) = x * poch (x + 1) p := by
  unfold poch
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

lemma poch_zero (x : ℝ) : poch x 0 = 1 := by
  unfold poch; simp

lemma poch_pos (x : ℝ) (hx : 0 < x) (p : ℕ) : 0 < poch x p := by
  unfold poch
  exact ascPochhammer_pos p x hx

/-! ### The three ingredients -/

/-- `(-1)^{k-l} / ((k-l)! (k+l+m-1)_{k-l})` -/
noncomputable def bb (m k l : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - l) / (((k - l).factorial : ℝ) * poch ((k : ℝ) + l + m - 1) (k - l))

/-- `n!(n-l)!/l! · (l+a)_{n-l}/(a)_{n-l}`, `a = (m+1)/2` -/
noncomputable def SS (m n l : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((n - l).factorial : ℝ) / (l.factorial : ℝ) *
    poch ((l : ℝ) + ((m : ℝ) + 1) / 2) (n - l) / poch (((m : ℝ) + 1) / 2) (n - l)

/-- the closed form `n!(n-k)!/k! · (m-1)/(m+2k-1) · (m+n)_k/(m+k-1)_k` -/
noncomputable def GG (m n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
    (((m : ℝ) - 1) / ((m : ℝ) + 2 * k - 1)) * poch ((m : ℝ) + n) k / poch ((m : ℝ) + k - 1) k

lemma bb_diag (m k : ℕ) : bb m k k = 1 := by
  unfold bb; simp [poch_zero]

lemma bb_succ_k (m k l : ℕ) (hm : 2 ≤ m) (hl : l ≤ k) :
    bb m (k + 1) l = bb m k l *
      (-((k : ℝ) + l + m - 1) / (((k : ℝ) + 1 - l) * (2 * k + m - 1) * (2 * k + m))) := by
  obtain ⟨p, rfl⟩ : ∃ p, k = l + p := ⟨k - l, by omega⟩
  unfold bb
  rw [show l + p + 1 - l = p + 1 by omega, show l + p - l = p by omega]
  have hx : (0 : ℝ) < (((l + p : ℕ) : ℝ) + l + m - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast; nlinarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l), (Nat.cast_nonneg p : (0:ℝ) ≤ p)]
  have e1 : (((l + p + 1 : ℕ) : ℝ) + l + m - 1) = (((l + p : ℕ) : ℝ) + l + m - 1) + 1 := by
    push_cast; ring
  rw [e1, poch_succ_right]
  have h2 : poch ((((l + p : ℕ) : ℝ) + l + m - 1) + 1) p *
      (((l + p : ℕ) : ℝ) + l + m - 1) =
      poch (((l + p : ℕ) : ℝ) + l + m - 1) p * ((((l + p : ℕ) : ℝ) + l + m - 1) + p) := by
    rw [← poch_succ_right, poch_succ_left, mul_comm]
  have hP : 0 < poch (((l + p : ℕ) : ℝ) + l + m - 1) p := poch_pos _ hx p
  have hP1 : 0 < poch ((((l + p : ℕ) : ℝ) + l + m - 1) + 1) p := poch_pos _ (by linarith) p
  have hf : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  rw [Nat.factorial_succ]
  push_cast at h2 hx hP hP1 ⊢
  set x : ℝ := (l : ℝ) + p + l + m - 1 with hxdef
  have hP1eq : poch (x + 1) p = poch x p * (x + p) / x := by
    field_simp
    linarith [h2]
  rw [hP1eq]
  have e2 : (l : ℝ) + p + 1 - l = p + 1 := by ring
  have e3 : 2 * ((l : ℝ) + p) + m - 1 = x + p := by rw [hxdef]; ring
  have e4 : 2 * ((l : ℝ) + p) + m = x + p + 1 := by rw [hxdef]; ring
  have e5 : (l : ℝ) + p + l + m - 1 = x := by rw [hxdef]
  try rw [e2]
  try rw [e3]
  try rw [e4]
  have hA : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hxp : (0 : ℝ) < x + p := by have := (Nat.cast_nonneg p : (0:ℝ) ≤ p); linarith
  have hxp1 : (0 : ℝ) < x + p + 1 := by linarith
  rw [pow_succ]
  field_simp
  ring

lemma bb_succ_l (m k l : ℕ) (hm : 2 ≤ m) (hl : l + 1 ≤ k) :
    bb m k (l + 1) = bb m k l * (-((k : ℝ) - l) * ((k : ℝ) + l + m - 1)) := by
  obtain ⟨p, rfl⟩ : ∃ p, k = l + 1 + p := ⟨k - l - 1, by omega⟩
  unfold bb
  rw [show l + 1 + p - (l + 1) = p by omega, show l + 1 + p - l = p + 1 by omega]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have eX1 : (((l + 1 + p : ℕ) : ℝ) + ((l + 1 : ℕ) : ℝ) + m - 1) =
      (((l + 1 + p : ℕ) : ℝ) + l + m - 1) + 1 := by push_cast; ring
  rw [eX1, poch_succ_left (((l + 1 + p : ℕ) : ℝ) + l + m - 1) p, Nat.factorial_succ]
  have hP1 : 0 < poch ((((l + 1 + p : ℕ) : ℝ) + l + m - 1) + 1) p :=
    poch_pos _ (by push_cast; linarith) p
  have hf : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
  generalize poch ((((l + 1 + p : ℕ) : ℝ) + l + m - 1) + 1) p = P at *
  have hx : ((l + 1 + p : ℕ) : ℝ) + l + m - 1 ≠ 0 := by push_cast; linarith
  have hP : P ≠ 0 := hP1.ne'
  push_cast at hx ⊢
  rw [pow_succ]
  field_simp
  ring

lemma SS_succ (m n l : ℕ) (hm : 2 ≤ m) (hl : l + 1 ≤ n) :
    SS m n (l + 1) = SS m n l * ((((m : ℝ) + 1) / 2 + n - l - 1) /
      (((n : ℝ) - l) * ((l : ℝ) + 1) * ((l : ℝ) + ((m : ℝ) + 1) / 2))) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = l + 1 + q := ⟨n - l - 1, by omega⟩
  unfold SS
  rw [show l + 1 + q - (l + 1) = q by omega, show l + 1 + q - l = q + 1 by omega]
  rw [poch_succ_left ((l : ℝ) + ((m : ℝ) + 1) / 2) q, poch_succ_right (((m : ℝ) + 1) / 2) q,
    Nat.factorial_succ, Nat.factorial_succ]
  have e1 : ((l + 1 : ℕ) : ℝ) + ((m : ℝ) + 1) / 2 = (l : ℝ) + ((m : ℝ) + 1) / 2 + 1 := by
    push_cast; ring
  rw [e1]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hPa : 0 < poch (((m : ℝ) + 1) / 2) q := poch_pos _ (by positivity) q
  have hPl : 0 < poch ((l : ℝ) + ((m : ℝ) + 1) / 2 + 1) q := poch_pos _ (by positivity) q
  have hf1 : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hf2 : (0 : ℝ) < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hnl : ((l + 1 + q : ℕ) : ℝ) - l ≠ 0 := by push_cast; linarith
  push_cast at hnl ⊢
  generalize poch (((m : ℝ) + 1) / 2) q = A at *
  generalize poch ((l : ℝ) + ((m : ℝ) + 1) / 2 + 1) q = B at *
  generalize (q.factorial : ℝ) = f1 at *
  generalize (l.factorial : ℝ) = f2 at *
  have hA : A ≠ 0 := hPa.ne'
  have hB : B ≠ 0 := hPl.ne'
  have hf1' : f1 ≠ 0 := hf1.ne'
  have hf2' : f2 ≠ 0 := hf2.ne'
  field_simp
  ring

lemma GG_succ (m n k : ℕ) (hm : 2 ≤ m) (hk : k + 1 ≤ n) :
    GG m n (k + 1) = GG m n k * (((m : ℝ) + n + k) * ((m : ℝ) + k - 1) /
      (((n : ℝ) - k) * ((k : ℝ) + 1) * ((m : ℝ) + 2 * k + 1) * ((m : ℝ) + 2 * k))) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = k + 1 + q := ⟨n - k - 1, by omega⟩
  unfold GG
  rw [show k + 1 + q - (k + 1) = q by omega, show k + 1 + q - k = q + 1 by omega]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have eA : (m : ℝ) + ((k + 1 : ℕ) : ℝ) - 1 = ((m : ℝ) + k - 1) + 1 := by push_cast; ring
  rw [eA, poch_succ_right (((m : ℝ) + k - 1) + 1) k,
    poch_succ_right ((m : ℝ) + ((k + 1 + q : ℕ) : ℝ)) k]
  have hrel : poch (((m : ℝ) + k - 1) + 1) k * ((m : ℝ) + k - 1) =
      poch ((m : ℝ) + k - 1) k * (((m : ℝ) + k - 1) + k) := by
    rw [← poch_succ_right, poch_succ_left, mul_comm]
  have hb : (0 : ℝ) < (m : ℝ) + k - 1 := by linarith
  have hP0 : 0 < poch ((m : ℝ) + k - 1) k := poch_pos _ hb k
  have hPn : 0 < poch ((m : ℝ) + ((k + 1 + q : ℕ) : ℝ)) k := poch_pos _ (by positivity) k
  have hf1 : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hf2 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hP1eq : poch (((m : ℝ) + k - 1) + 1) k =
      poch ((m : ℝ) + k - 1) k * (((m : ℝ) + k - 1) + k) / ((m : ℝ) + k - 1) := by
    field_simp; linarith [hrel]
  rw [hP1eq, Nat.factorial_succ, Nat.factorial_succ]
  have h1 : (m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 1 ≠ 0 := by push_cast; linarith
  have h2 : (m : ℝ) + 2 * (k : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (m : ℝ) + k - 1 ≠ 0 := by linarith
  have h4 : ((k + 1 + q : ℕ) : ℝ) - k ≠ 0 := by push_cast; linarith
  have h5 : (m : ℝ) - 1 ≠ 0 := by linarith
  push_cast at h1 h4 hPn ⊢
  generalize poch ((m : ℝ) + k - 1) k = A at *
  generalize poch ((m : ℝ) + ((k : ℝ) + 1 + q)) k = B at *
  generalize (q.factorial : ℝ) = f1 at *
  generalize (k.factorial : ℝ) = f2 at *
  have hA : A ≠ 0 := hP0.ne'
  have hB : B ≠ 0 := hPn.ne'
  have hf1' : f1 ≠ 0 := hf1.ne'
  have hf2' : f2 ≠ 0 := hf2.ne'
  rw [show ((m : ℝ) + 2 * ((k : ℝ) + 1) - 1) = (m : ℝ) + 2 * k + 1 by ring,
    show ((m : ℝ) + k - 1 + k) = (m : ℝ) + 2 * k - 1 by ring,
    show ((m : ℝ) + k - 1 + 1 + k) = (m : ℝ) + 2 * k by ring,
    show ((k : ℝ) + 1 + q - k) = (q : ℝ) + 1 by ring]
  have hD1 : (m : ℝ) + 2 * k + 1 ≠ 0 := by positivity
  have hD2 : (m : ℝ) + 2 * k ≠ 0 := by positivity
  have hE : (m : ℝ) + ((k : ℝ) + 1 + q) + k ≠ 0 := by positivity
  have hK1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hQ1 : (q : ℝ) + 1 ≠ 0 := by positivity
  generalize ((k + 1 + q).factorial : ℝ) = N at *
  generalize (m : ℝ) + 2 * k + 1 = D1 at *
  generalize (m : ℝ) + 2 * k - 1 = D3 at *
  generalize (m : ℝ) + 2 * k = D2 at *
  generalize (m : ℝ) + k - 1 = D4 at *
  generalize (m : ℝ) - 1 = M1 at *
  generalize (m : ℝ) + ((k : ℝ) + 1 + q) + k = E at *
  generalize (k : ℝ) + 1 = K1 at *
  generalize (q : ℝ) + 1 = Q1 at *
  field_simp

/-! ### The WZ pair -/

noncomputable def FF (m n k l : ℕ) : ℝ := bb m k l * SS m n l / GG m n k

/-- the WZ certificate -/
noncomputable def Rc (m n k l : ℕ) : ℝ :=
  -(l : ℝ) * ((l : ℝ) + ((m : ℝ) + 1) / 2 - 1) * ((m : ℝ) + 2 * k) * ((l : ℝ) - n - 1) /
    ((((m : ℝ) + 1) / 2 + k - 1) * ((m : ℝ) + k - 1) * ((k : ℝ) - l + 1) * ((m : ℝ) + k + n))

lemma GG_pos (m n k : ℕ) (hm : 2 ≤ m) (hk : k ≤ n) : 0 < GG m n k := by
  unfold GG
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (0 : ℝ) < (m : ℝ) + k - 1 := by linarith
  have h2 : (0 : ℝ) < (m : ℝ) + 2 * k - 1 := by linarith
  have h3 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hp1 := poch_pos ((m : ℝ) + n) (by positivity) k
  have hp2 := poch_pos ((m : ℝ) + k - 1) h1 k
  have hf1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf2 : (0 : ℝ) < ((n - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf3 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  positivity

lemma wz_scalar (K L M N : ℝ) (h1 : K + 1 - L ≠ 0) (h2 : 2 * K + M - 1 ≠ 0) (h3 : 2 * K + M ≠ 0)
    (h4 : M + N + K ≠ 0) (h5 : M + K - 1 ≠ 0) (h6 : N - K ≠ 0) (h7 : K + 1 ≠ 0)
    (h8 : M + 2 * K + 1 ≠ 0) (h9 : M + 2 * K ≠ 0)
    (h11 : K - L ≠ 0) (h13 : N - L ≠ 0) (h14 : L + 1 ≠ 0)
    (h15 : L + (M + 1) / 2 ≠ 0) :
    (-(K + L + M - 1) / ((K + 1 - L) * (2 * K + M - 1) * (2 * K + M))) /
        ((M + N + K) * (M + K - 1) / ((N - K) * (K + 1) * (M + 2 * K + 1) * (M + 2 * K))) - 1 =
      -(L + 1) * (L + 1 + (M + 1) / 2 - 1) * (M + 2 * K) * (L + 1 - N - 1) /
          (((M + 1) / 2 + K - 1) * (M + K - 1) * (K - (L + 1) + 1) * (M + K + N)) *
        ((-(K - L) * (K + L + M - 1)) *
          (((M + 1) / 2 + N - L - 1) / ((N - L) * (L + 1) * (L + (M + 1) / 2)))) -
      -L * (L + (M + 1) / 2 - 1) * (M + 2 * K) * (L - N - 1) /
          (((M + 1) / 2 + K - 1) * (M + K - 1) * (K - L + 1) * (M + K + N)) := by
  set Dd := (K + 1 - L) * (2 * K + M - 1) * (M + N + K) * (M + K - 1) with hDd
  have hD : Dd ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h4) h5
  have hA : (M + 1) / 2 + K - 1 ≠ 0 := by
    intro h; apply h2; linarith
  have h12 : M + K + N ≠ 0 := by intro h; apply h4; linarith
  have h16 : K - L + 1 ≠ 0 := by intro h; apply h1; linarith
  have t1 : (-(K + L + M - 1) / ((K + 1 - L) * (2 * K + M - 1) * (2 * K + M))) /
        ((M + N + K) * (M + K - 1) / ((N - K) * (K + 1) * (M + 2 * K + 1) * (M + 2 * K))) =
      (-(K + L + M - 1) * (N - K) * (K + 1) * (M + 2 * K + 1)) / Dd := by
    rw [div_div_div_eq, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) (mul_ne_zero h4 h5)) hD]
    ring
  have t2 : -(L + 1) * (L + 1 + (M + 1) / 2 - 1) * (M + 2 * K) * (L + 1 - N - 1) /
          (((M + 1) / 2 + K - 1) * (M + K - 1) * (K - (L + 1) + 1) * (M + K + N)) *
        ((-(K - L) * (K + L + M - 1)) *
          (((M + 1) / 2 + N - L - 1) / ((N - L) * (L + 1) * (L + (M + 1) / 2)))) =
      (-2 * (M + 2 * K) * (K + L + M - 1) * ((M + 1) / 2 + N - L - 1) * (K + 1 - L)) / Dd := by
    have hk : K - (L + 1) + 1 = K - L := by ring
    have hl : L + 1 + (M + 1) / 2 - 1 = L + (M + 1) / 2 := by ring
    have hn : L + 1 - N - 1 = -(N - L) := by ring
    rw [hk, hl, hn, mul_div_assoc', div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA h5) h11) h12)
        (mul_ne_zero (mul_ne_zero h13 h14) h15)) hD]
    ring
  have t0 : -L * (L + (M + 1) / 2 - 1) * (M + 2 * K) * (L - N - 1) /
          (((M + 1) / 2 + K - 1) * (M + K - 1) * (K - L + 1) * (M + K + N)) =
      (-2 * L * (L + (M + 1) / 2 - 1) * (M + 2 * K) * (L - N - 1)) / Dd := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hA h5) h16) h12) hD]
    ring
  rw [t1, t2, t0, div_sub_one hD, div_sub_div_same]
  congr 1
  rw [hDd]
  ring

lemma wz_step (m n k l : ℕ) (hm : 2 ≤ m) (hl : l + 1 ≤ k) (hk : k + 1 ≤ n) :
    FF m n (k + 1) l - FF m n k l =
      Rc m n k (l + 1) * FF m n k (l + 1) - Rc m n k l * FF m n k l := by
  have hG := GG_pos m n k hm (by omega)
  unfold FF
  rw [bb_succ_k m k l hm (by omega), GG_succ m n k hm hk, bb_succ_l m k l hm hl,
    SS_succ m n l hm (by omega)]
  unfold Rc
  generalize bb m k l = B at *
  generalize SS m n l = S at *
  generalize GG m n k = G at *
  push_cast
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlk : (l : ℝ) + 1 ≤ k := by exact_mod_cast hl
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have key := wz_scalar (k : ℝ) (l : ℝ) (m : ℝ) (n : ℝ) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hγ : (m : ℝ) + n + k ≠ 0 ∧ (m : ℝ) + k - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hγ' : ((m : ℝ) + n + k) * ((m : ℝ) + k - 1) /
      (((n : ℝ) - k) * ((k : ℝ) + 1) * ((m : ℝ) + 2 * k + 1) * ((m : ℝ) + 2 * k)) ≠ 0 := by
    apply div_ne_zero (mul_ne_zero hγ.1 hγ.2)
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
    linarith
  have hG' : G ≠ 0 := hG.ne'
  generalize (-((k : ℝ) + l + m - 1) / (((k : ℝ) + 1 - l) * (2 * k + m - 1) * (2 * k + m))) = X1
    at key ⊢
  generalize ((m : ℝ) + n + k) * ((m : ℝ) + k - 1) /
      (((n : ℝ) - k) * ((k : ℝ) + 1) * ((m : ℝ) + 2 * k + 1) * ((m : ℝ) + 2 * k)) = X2
    at key hγ' ⊢
  generalize -((l : ℝ) + 1) * ((l : ℝ) + 1 + ((m : ℝ) + 1) / 2 - 1) * ((m : ℝ) + 2 * k) *
      ((l : ℝ) + 1 - n - 1) / ((((m : ℝ) + 1) / 2 + k - 1) * ((m : ℝ) + k - 1) *
        ((k : ℝ) - ((l : ℝ) + 1) + 1) * ((m : ℝ) + k + n)) = Y1 at key ⊢
  generalize -((k : ℝ) - l) * ((k : ℝ) + l + m - 1) = X3 at key ⊢
  generalize (((m : ℝ) + 1) / 2 + n - l - 1) / (((n : ℝ) - l) * ((l : ℝ) + 1) *
      ((l : ℝ) + ((m : ℝ) + 1) / 2)) = X4 at key ⊢
  generalize -(l : ℝ) * ((l : ℝ) + ((m : ℝ) + 1) / 2 - 1) * ((m : ℝ) + 2 * k) * ((l : ℝ) - n - 1) /
      ((((m : ℝ) + 1) / 2 + k - 1) * ((m : ℝ) + k - 1) * ((k : ℝ) - l + 1) * ((m : ℝ) + k + n)) = Y0
    at key ⊢
  calc B * X1 * S / (G * X2) - B * S / G = (B * S / G) * (X1 / X2 - 1) := by
        field_simp
    _ = (B * S / G) * (Y1 * (X3 * X4) - Y0) := by rw [key]
    _ = Y1 * (B * X3 * (S * X4) / G) - Y0 * (B * S / G) := by ring

lemma bd_scalar (K M N : ℝ) (hK : 0 ≤ K) (hM : 2 ≤ M) (hKN : K + 1 ≤ N) :
    (-(K + K + M - 1) / ((K + 1 - K) * (2 * K + M - 1) * (2 * K + M))) /
        ((M + N + K) * (M + K - 1) / ((N - K) * (K + 1) * (M + 2 * K + 1) * (M + 2 * K))) - 1 +
      (((M + 1) / 2 + N - K - 1) / ((N - K) * (K + 1) * (K + (M + 1) / 2))) /
        ((M + N + K) * (M + K - 1) / ((N - K) * (K + 1) * (M + 2 * K + 1) * (M + 2 * K))) +
      -K * (K + (M + 1) / 2 - 1) * (M + 2 * K) * (K - N - 1) /
        (((M + 1) / 2 + K - 1) * (M + K - 1) * (K - K + 1) * (M + K + N)) = 0 := by
  have h1 : (2 * K + M - 1) ≠ 0 := by linarith
  have h2 : (2 * K + M) ≠ 0 := by linarith
  have h3 : M + N + K ≠ 0 := by linarith
  have h4 : M + K - 1 ≠ 0 := by linarith
  have h5 : N - K ≠ 0 := by linarith
  have h6 : K + 1 ≠ 0 := by linarith
  have h7 : M + 2 * K + 1 ≠ 0 := by linarith
  have h8 : M + 2 * K ≠ 0 := by linarith
  have h9 : K + (M + 1) / 2 ≠ 0 := by linarith
  have h10 : (M + 1) / 2 + K - 1 ≠ 0 := by linarith
  have h11 : M + K + N ≠ 0 := by linarith
  have h12 : K + 1 - K ≠ 0 := by linarith
  have h13 : K - K + 1 ≠ 0 := by linarith
  set Dd := (M + N + K) * (M + K - 1) with hDd
  have hD : Dd ≠ 0 := mul_ne_zero h3 h4
  have t1 : (-(K + K + M - 1) / ((K + 1 - K) * (2 * K + M - 1) * (2 * K + M))) /
        ((M + N + K) * (M + K - 1) / ((N - K) * (K + 1) * (M + 2 * K + 1) * (M + 2 * K))) =
      (-(N - K) * (K + 1) * (M + 2 * K + 1)) / Dd := by
    rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h12 h1) h2)
      (mul_ne_zero h3 h4)) hD]
    ring
  have t2 : (((M + 1) / 2 + N - K - 1) / ((N - K) * (K + 1) * (K + (M + 1) / 2))) /
        ((M + N + K) * (M + K - 1) / ((N - K) * (K + 1) * (M + 2 * K + 1) * (M + 2 * K))) =
      ((M + 2 * N - 2 * K - 1) * (M + 2 * K)) / Dd := by
    rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h5 h6) h9)
      (mul_ne_zero h3 h4)) hD]
    ring
  have t3 : -K * (K + (M + 1) / 2 - 1) * (M + 2 * K) * (K - N - 1) /
        (((M + 1) / 2 + K - 1) * (M + K - 1) * (K - K + 1) * (M + K + N)) =
      (-K * (M + 2 * K) * (K - N - 1)) / Dd := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h10 h4) h13) h11) hD]
    ring
  rw [t1, t2, t3, div_sub_one hD, ← add_div, ← add_div, div_eq_zero_iff]
  left
  rw [hDd]
  ring

lemma wz_boundary (m n k : ℕ) (hm : 2 ≤ m) (hk : k + 1 ≤ n) :
    FF m n (k + 1) k - FF m n k k + FF m n (k + 1) (k + 1) + Rc m n k k * FF m n k k = 0 := by
  have hG := GG_pos m n k hm (by omega)
  unfold FF
  rw [bb_succ_k m k k hm le_rfl, GG_succ m n k hm hk, bb_diag, bb_diag, SS_succ m n k hm hk]
  unfold Rc
  generalize SS m n k = S at *
  generalize GG m n k = G at *
  push_cast
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := bd_scalar (k : ℝ) (m : ℝ) (n : ℝ) hk0 hm2 hkn
  have hγ' : ((m : ℝ) + n + k) * ((m : ℝ) + k - 1) /
      (((n : ℝ) - k) * ((k : ℝ) + 1) * ((m : ℝ) + 2 * k + 1) * ((m : ℝ) + 2 * k)) ≠ 0 := by
    apply div_ne_zero (mul_ne_zero (by linarith) (by linarith))
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
    linarith
  have hG' : G ≠ 0 := hG.ne'
  generalize (-((k : ℝ) + k + m - 1) / (((k : ℝ) + 1 - k) * (2 * k + m - 1) * (2 * k + m))) = X1
    at key ⊢
  generalize ((m : ℝ) + n + k) * ((m : ℝ) + k - 1) /
      (((n : ℝ) - k) * ((k : ℝ) + 1) * ((m : ℝ) + 2 * k + 1) * ((m : ℝ) + 2 * k)) = X2
    at key hγ' ⊢
  generalize (((m : ℝ) + 1) / 2 + n - k - 1) / (((n : ℝ) - k) * ((k : ℝ) + 1) *
      ((k : ℝ) + ((m : ℝ) + 1) / 2)) = X4 at key ⊢
  generalize -(k : ℝ) * ((k : ℝ) + ((m : ℝ) + 1) / 2 - 1) * ((m : ℝ) + 2 * k) * ((k : ℝ) - n - 1) /
      ((((m : ℝ) + 1) / 2 + k - 1) * ((m : ℝ) + k - 1) * ((k : ℝ) - k + 1) * ((m : ℝ) + k + n)) = Y
    at key ⊢
  calc 1 * X1 * S / (G * X2) - 1 * S / G + 1 * (S * X4) / (G * X2) + Y * (1 * S / G)
      = (S / G) * (X1 / X2 - 1 + X4 / X2 + Y) := by
        first | (field_simp; ring) | field_simp
    _ = 0 := by rw [key, mul_zero]

/-- the telescoped WZ sum -/
theorem sum_FF (m n : ℕ) (hm : 2 ≤ m) : ∀ k ≤ n, ∑ l ∈ Finset.range (k + 1), FF m n k l = 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.sum_range_one]
    unfold FF
    rw [bb_diag]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : 0 < poch (((m : ℝ) + 1) / 2) n := poch_pos _ (by positivity) n
    have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have e1 : SS m n 0 = (n.factorial : ℝ) * (n.factorial : ℝ) := by
      unfold SS
      rw [Nat.sub_zero, Nat.factorial_zero, Nat.cast_zero, zero_add, Nat.cast_one, div_one,
        mul_div_assoc, div_self hp.ne', mul_one]
    have e2 : GG m n 0 = (n.factorial : ℝ) * (n.factorial : ℝ) := by
      unfold GG
      rw [Nat.sub_zero, Nat.factorial_zero, Nat.cast_zero, Nat.cast_one, div_one, poch_zero,
        poch_zero, mul_zero, add_zero, div_self (by linarith : (m : ℝ) - 1 ≠ 0), mul_one, mul_one,
        div_one]
    rw [e1, e2, one_mul, div_self (by positivity)]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have hsplit : ∑ l ∈ Finset.range (k + 1), FF m n (k + 1) l =
        ∑ l ∈ Finset.range (k + 1), FF m n k l +
          ∑ l ∈ Finset.range (k + 1), (FF m n (k + 1) l - FF m n k l) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      ring
    rw [hsplit, ih', Finset.sum_range_succ]
    have htel : ∑ l ∈ Finset.range k, (FF m n (k + 1) l - FF m n k l) =
        ∑ l ∈ Finset.range k, (Rc m n k (l + 1) * FF m n k (l + 1) - Rc m n k l * FF m n k l) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mem_range] at hl
      exact wz_step m n k l hm (by omega) (by omega)
    rw [htel, Finset.sum_range_sub (fun l => Rc m n k l * FF m n k l)]
    have hR0 : Rc m n k 0 = 0 := by unfold Rc; simp
    rw [hR0, zero_mul, sub_zero]
    have hb := wz_boundary m n k hm (by omega)
    linarith

/-- **(E72)**: the closed form of `Σ_l B_{k,l} S_{m,n,n-l}` (a Pfaff–Saalschütz evaluation) -/
theorem sum_bb_SS (m n k : ℕ) (hm : 2 ≤ m) (hk : k ≤ n) :
    ∑ l ∈ Finset.range (k + 1), bb m k l * SS m n l = GG m n k := by
  have h := sum_FF m n hm k hk
  have hG := (GG_pos m n k hm hk).ne'
  unfold FF at h
  rw [← Finset.sum_div, div_eq_one_iff_eq hG] at h
  exact h

/-! ### (E46) -/

lemma poch_nat (N k : ℕ) : poch (N : ℝ) k = ((N.ascFactorial k : ℕ) : ℝ) := by
  unfold poch
  rw [← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial]

lemma poch_reflect (y : ℝ) : ∀ p : ℕ, poch (-y) p = (-1) ^ p * poch (y - p + 1) p := by
  intro p
  induction p with
  | zero => simp [poch_zero]
  | succ p ih =>
    rw [poch_succ_right, ih, poch_succ_left (y - ((p + 1 : ℕ) : ℝ) + 1) p]
    push_cast
    have e : y - ((p : ℝ) + 1) + 1 + 1 = y - p + 1 := by ring
    rw [e, pow_succ]
    ring

lemma sum_bb_cf (m n k : ℕ) (hm : 2 ≤ m) (hk : k ≤ n) :
    ∑ l ∈ Finset.range (k + 1), bb m k l * ((((n - l).factorial : ℝ)) ^ 2 * (n.choose (n - l) : ℝ)) =
      (n.factorial : ℝ) * ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
        hyp2F1 k ((n : ℝ) - k + 1) (2 - (m : ℝ) - 2 * k) (-1) := by
  unfold hyp2F1
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_range] at hp
  have hpk : p ≤ k := by omega
  rw [show k + 1 - 1 - p = k - p by omega]
  unfold bb
  rw [show k - (k - p) = p by omega, show n - (k - p) = n - k + p by omega]
  -- the Pochhammer symbols
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hrefl := poch_reflect ((m : ℝ) + 2 * k - 2) p
  have e1 : -((m : ℝ) + 2 * k - 2) = 2 - (m : ℝ) - 2 * k := by ring
  have e2 : (m : ℝ) + 2 * k - 2 - p + 1 = (k : ℝ) + ((k - p : ℕ) : ℝ) + m - 1 := by
    rw [Nat.cast_sub hpk]; ring
  rw [e1, e2] at hrefl
  have hpos : 0 < poch ((k : ℝ) + ((k - p : ℕ) : ℝ) + m - 1) p := by
    apply poch_pos
    rw [Nat.cast_sub hpk]
    have : (p : ℝ) ≤ k := by exact_mod_cast hpk
    linarith
  -- factorial identities
  have F1 : (n - k).factorial * (n - k + 1).ascFactorial p = (n - k + p).factorial :=
    Nat.factorial_mul_ascFactorial (n - k) p
  have F2 : k.choose p * p.factorial * (k - p).factorial = k.factorial :=
    Nat.choose_mul_factorial_mul_factorial hpk
  have F3 : n.choose (n - k + p) * (n - k + p).factorial * (k - p).factorial = n.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n - k + p ≤ n by omega)
    rwa [show n - (n - k + p) = k - p by omega] at this
  have hpn : poch ((n : ℝ) - k + 1) p = (((n - k + 1).ascFactorial p : ℕ) : ℝ) := by
    rw [show (n : ℝ) - k + 1 = ((n - k + 1 : ℕ) : ℝ) by rw [Nat.cast_add, Nat.cast_sub hk]; ring,
      poch_nat]
  rw [hpn, hrefl]
  have F1r : ((n - k).factorial : ℝ) * (((n - k + 1).ascFactorial p : ℕ) : ℝ) =
      ((n - k + p).factorial : ℝ) := by exact_mod_cast F1
  have F2r : ((k.choose p : ℕ) : ℝ) * (p.factorial : ℝ) * ((k - p).factorial : ℝ) =
      (k.factorial : ℝ) := by exact_mod_cast F2
  have F3r : ((n.choose (n - k + p) : ℕ) : ℝ) * ((n - k + p).factorial : ℝ) *
      ((k - p).factorial : ℝ) = (n.factorial : ℝ) := by exact_mod_cast F3
  rw [← F3r, ← F2r, ← F1r]
  have h1 : ((p.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (((k - p).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h3 : (((n - k).factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h4 : ((k.choose p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hpk).ne'
  have h5 : (((n - k + 1).ascFactorial p : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ascFactorial_pos _ _).ne'
  have h6 : poch ((k : ℝ) + ((k - p : ℕ) : ℝ) + m - 1) p ≠ 0 := hpos.ne'
  have h7 : ((-1 : ℝ) ^ p) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

end E72W

open T6W312 E72W in
lemma perk (m n k : ℕ) (hm : 2 ≤ m) (hk : k ≤ n) (F : ℝ) :
    ((Nat.choose (m + n - 1) n : ℕ) : ℝ) ^ 2 *
        ((n.factorial : ℝ) * ((n - k).factorial : ℝ) / (k.factorial : ℝ) * F) * GG m n k /
      (dimIrr m k * (alpha m n k k) ^ 2) =
    poch ((m : ℝ) + k - 1) k / poch ((m : ℝ) + n) k * F := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- factorial relations
  have N1 : (m + n - 1).choose n * n.factorial * (m - 1).factorial = (m + n - 1).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ m + n - 1 by omega)
    rwa [show m + n - 1 - n = m - 1 by omega] at this
  have N1' : (m - 1).factorial = (m - 1) * (m - 2).factorial := by
    rw [show m - 1 = (m - 2) + 1 by omega, Nat.factorial_succ]
  have N2 : (k + m - 2).choose k * k.factorial * (m - 2).factorial = (k + m - 2).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + m - 2 by omega)
    rwa [show k + m - 2 - k = m - 2 by omega] at this
  have N3 : (k + m - 2).factorial * (m + k - 1).ascFactorial k = (m + 2 * k - 2).factorial := by
    have := Nat.factorial_mul_ascFactorial (k + m - 2) k
    rwa [show k + m - 2 + 1 = m + k - 1 by omega, show k + m - 2 + k = m + 2 * k - 2 by omega]
      at this
  have N4 : (m + n - 1).factorial * (m + n).ascFactorial k = (m + n + k - 1).factorial := by
    have := Nat.factorial_mul_ascFactorial (m + n - 1) k
    rwa [show m + n - 1 + 1 = m + n by omega, show m + n - 1 + k = m + n + k - 1 by omega]
      at this
  have N5 : (k + m + k - 1).factorial = (m + 2 * k - 1) * (m + 2 * k - 2).factorial := by
    rw [show k + m + k - 1 = (m + 2 * k - 2) + 1 by omega, Nat.factorial_succ,
      show m + 2 * k - 2 + 1 = m + 2 * k - 1 by omega]
  -- real versions
  have c1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((m + 2 * k - 1 : ℕ) : ℝ) = (m : ℝ) + 2 * k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have p1 : poch ((m : ℝ) + k - 1) k = (((m + k - 1).ascFactorial k : ℕ) : ℝ) := by
    rw [show (m : ℝ) + k - 1 = ((m + k - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, E72W.poch_nat]
  have p2 : poch ((m : ℝ) + n) k = (((m + n).ascFactorial k : ℕ) : ℝ) := by
    rw [show (m : ℝ) + n = ((m + n : ℕ) : ℝ) by push_cast; ring, E72W.poch_nat]
  unfold GG dimIrr alpha
  rw [p1, p2, Nat.sub_self, Nat.factorial_zero, one_mul]
  have R1 : (((m + n - 1).choose n : ℕ) : ℝ) * (n.factorial : ℝ) * ((m : ℝ) - 1) *
      ((m - 2).factorial : ℝ) = ((m + n - 1).factorial : ℝ) := by
    rw [← c1]; exact_mod_cast (by rw [mul_assoc _ (m - 1), ← N1', N1])
  have R2 : (((k + m - 2).choose k : ℕ) : ℝ) * (k.factorial : ℝ) * ((m - 2).factorial : ℝ) =
      ((k + m - 2).factorial : ℝ) := by exact_mod_cast N2
  have R3 : ((k + m - 2).factorial : ℝ) * (((m + k - 1).ascFactorial k : ℕ) : ℝ) =
      ((m + 2 * k - 2).factorial : ℝ) := by exact_mod_cast N3
  have R4 : ((m + n - 1).factorial : ℝ) * (((m + n).ascFactorial k : ℕ) : ℝ) =
      ((m + n + k - 1).factorial : ℝ) := by exact_mod_cast N4
  have R5 : (((k + m + k - 1).factorial : ℕ) : ℝ) = ((m : ℝ) + 2 * k - 1) *
      ((m + 2 * k - 2).factorial : ℝ) := by rw [← c2]; exact_mod_cast N5
  push_cast
  rw [R5]
  -- express everything through independent atoms
  have ha : (0 : ℝ) < ((m + n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hb : (0 : ℝ) < ((m + 2 * k - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hc : (0 : ℝ) < ((k + m - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hd : (0 : ℝ) < ((m + n + k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < ((n - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hg : (0 : ℝ) < ((m - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hh : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hM : (m : ℝ) - 1 ≠ 0 := by linarith
  have hK : (m : ℝ) + 2 * k - 1 ≠ 0 := by linarith
  have hK' : 2 * (k : ℝ) + m - 1 ≠ 0 := by linarith
  have eC1 : (((m + n - 1).choose n : ℕ) : ℝ) = ((m + n - 1).factorial : ℝ) /
      ((n.factorial : ℝ) * (((m : ℝ) - 1) * ((m - 2).factorial : ℝ))) := by
    rw [eq_div_iff (by positivity), ← R1]; ring
  have eC2 : (((k + m - 2).choose k : ℕ) : ℝ) = ((k + m - 2).factorial : ℝ) /
      ((k.factorial : ℝ) * ((m - 2).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity), ← R2]; ring
  have eP1 : (((m + k - 1).ascFactorial k : ℕ) : ℝ) = ((m + 2 * k - 2).factorial : ℝ) /
      ((k + m - 2).factorial : ℝ) := by
    rw [eq_div_iff (by positivity), ← R3]; ring
  have eP2 : (((m + n).ascFactorial k : ℕ) : ℝ) = ((m + n + k - 1).factorial : ℝ) /
      ((m + n - 1).factorial : ℝ) := by
    rw [eq_div_iff (by positivity), ← R4]; ring
  rw [eC1, eC2, eP1, eP2]
  generalize ((m + n - 1).factorial : ℝ) = a at *
  generalize ((m + 2 * k - 2).factorial : ℝ) = b at *
  generalize ((k + m - 2).factorial : ℝ) = c at *
  generalize ((m + n + k - 1).factorial : ℝ) = d at *
  generalize ((n - k).factorial : ℝ) = e at *
  generalize (k.factorial : ℝ) = f at *
  generalize ((m - 2).factorial : ℝ) = g at *
  generalize (n.factorial : ℝ) = h at *
  have hK2 : 2 * (k : ℝ) + m - 1 = (m : ℝ) + 2 * k - 1 := by ring
  rw [hK2]
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne'
  have hd' := hd.ne'
  have he' := he.ne'
  have hf' := hf.ne'
  have hg' := hg.ne'
  have hh' := hh.ne'
  field_simp

open T6W312 E72W in
lemma cf_le_one (m n : ℕ) (h : n ≤ m) : ∀ i, ((Scf m n h : Cfg m n) : Fin m → ℕ) i ≤ 1 := by
  intro i
  unfold Scf
  dsimp only
  split_ifs <;> omega

open T6W312 E72W in
lemma pi_single_herm (m n : ℕ) (P : Op m n) (hP : P.IsHermitian) :
    ∀ k, ((Pi.single n P : (k : ℕ) → Op m k) k).IsHermitian := by
  intro k
  by_cases hk : k = n
  · subst hk; rw [Pi.single_eq_same]; exact hP
  · rw [Pi.single_eq_of_ne hk]; exact Matrix.isHermitian_zero

open T6W312 E72W in
lemma main_case (m n : ℕ) (hnm : n ≤ m) (hm : 2 ≤ m) :
    P2 m n =
      ∑ k ∈ Finset.range (n + 1),
        poch ((m : ℝ) + k - 1) k / poch ((m : ℝ) + n) k *
          hyp2F1 k ((n : ℝ) - k + 1) (2 - (m : ℝ) - 2 * k) (-1) := by
  unfold P2
  rw [dif_pos hnm]
  have hint : ∀ S : Cfg m n,
      ∫ U, (pU m n hnm (U : Matrix (Fin m) (Fin m) ℂ) S) ^ 2
          ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin m)) =
        ∑ k ∈ Finset.range (n + 1), 1 / dimIrr m k *
          hsNorm m n (proj m n k (fockProj (Scf m n hnm))) ^ 2 *
          hsNorm m n (proj m n k (fockProj S)) ^ 2 := by
    intro S
    have h2 := proposition_2 m n hm (Pi.single n (fockProj (Scf m n hnm)))
      (Pi.single n (fockProj S)) (pi_single_herm m n _ (fockProj_herm _))
      (pi_single_herm m n _ (fockProj_herm _))
      (Or.inl (fun k hk => Pi.single_eq_of_ne hk _))
    rw [Pi.single_eq_same, Pi.single_eq_same] at h2
    rw [← h2]
    congr 1
    funext U
    rw [pU_eq_fU]
  rw [Finset.sum_congr rfl (fun S _ => hint S), Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have hkn : k ≤ n := by omega
  -- the collision-free input
  have hcfv : hsNorm m n (proj m n k (fockProj (Scf m n hnm))) ^ 2 =
      (alpha m n k k)⁻¹ * ((n.factorial : ℝ) * ((n - k).factorial : ℝ) / (k.factorial : ℝ) *
        hyp2F1 k ((n : ℝ) - k + 1) (2 - (m : ℝ) - 2 * k) (-1)) := by
    rw [hsNorm_sq_herm _ (proj_herm hm n k hkn _ (fockProj_herm _)),
      theorem_5 m n k hm hkn _ (fockProj_herm _), ← sum_bb_cf m n k hm hkn]
    have hg : ∀ l ∈ Finset.range (k + 1), gk m n l (fockProj (Scf m n hnm)) =
        (((((n - l).factorial : ℝ)) ^ 2 * (n.choose (n - l) : ℝ) : ℝ) : ℂ) := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [(lemma_4 m n l (by omega) (Scf m n hnm)).2.1 (cf_le_one m n hnm)]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun l hl => by rw [hg l hl])]
    have hb : ∀ l, ((((-1 : ℝ) ^ (k - l)) /
        (((k - l).factorial : ℝ) * poch ((k : ℝ) + l + m - 1) (k - l)) : ℝ) : ℂ) =
        ((bb m k l : ℝ) : ℂ) := fun l => rfl
    simp only [hb, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_inv,
      Complex.ofReal_re]
  -- the sum over outputs
  have hSv : ∑ S : Cfg m n, hsNorm m n (proj m n k (fockProj S)) ^ 2 =
      (alpha m n k k)⁻¹ * ((Fintype.card (Cfg m n) : ℝ) * GG m n k) := by
    have h1 : ∀ S : Cfg m n, hsNorm m n (proj m n k (fockProj S)) ^ 2 =
        ((((alpha m n k k : ℝ) : ℂ)⁻¹ * ∑ l ∈ Finset.range (k + 1),
          ((bb m k l : ℝ) : ℂ) * gk m n l (fockProj S))).re := by
      intro S
      rw [hsNorm_sq_herm _ (proj_herm hm n k hkn _ (fockProj_herm _)),
        theorem_5 m n k hm hkn _ (fockProj_herm _)]
      rfl
    rw [Finset.sum_congr rfl (fun S _ => h1 S), ← Complex.re_sum, ← Finset.mul_sum,
      Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have h9 : ∀ l ∈ Finset.range (k + 1), ∑ S : Cfg m n, gk m n l (fockProj S) =
        (((Fintype.card (Cfg m n) : ℝ) * SS m n l : ℝ) : ℂ) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have h := proposition_9 m n (n - l) (by omega)
      rw [show n - (n - l) = l by omega] at h
      rw [h]
      congr 1
      have e : (n : ℝ) - ((n - l : ℕ) : ℝ) = l := by rw [Nat.cast_sub (by omega)]; ring
      rw [e]
      unfold SS
      ring
    rw [Finset.sum_congr rfl (fun l hl => by rw [h9 l hl])]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_inv,
      Complex.ofReal_re]
    rw [show ∑ l ∈ Finset.range (k + 1), bb m k l * ((Fintype.card (Cfg m n) : ℝ) * SS m n l) =
        (Fintype.card (Cfg m n) : ℝ) * ∑ l ∈ Finset.range (k + 1), bb m k l * SS m n l by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring,
      sum_bb_SS m n k hm hkn]
  rw [← Finset.mul_sum, hSv, hcfv, card_Cfg]
  rw [← perk m n k hm hkn]
  ring

open T6W312 E72W in
lemma pU_small (m n : ℕ) (hnm : n ≤ m) (hm : m < 2) (U : Matrix.unitaryGroup (Fin m) ℂ)
    (S : Cfg m n) : pU m n hnm (U : Matrix (Fin m) (Fin m) ℂ) S = 1 := by
  unfold pU phi
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [Matrix.permanent_isEmpty]
    have h0 : ∀ T : Cfg m 0, ∀ i, (T : Fin m → ℕ) i = 0 := by
      intro T i
      have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
      exact (Finset.sum_eq_zero_iff.mp hT) i (Finset.mem_univ i)
    simp [h0]
  · have hm1 : m = 1 := by omega
    have hn1 : n = 1 := by omega
    subst hm1 hn1
    have h1 : ∀ T : Cfg 1 1, (T : Fin 1 → ℕ) 0 = 1 := by
      intro T
      have hT := Finset.Nat.mem_antidiagonalTuple.mp T.2
      simpa using hT
    rw [Matrix.permanent_eq_elem_of_subsingleton _ 0]
    have hU := (Matrix.mem_unitaryGroup_iff').mp U.2
    have hU00 := congrFun (congrFun hU 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq, Matrix.star_apply] at hU00
    have e1 : ∀ T : Cfg 1 1, ∀ a : Fin 1, expand T a = 0 := fun _ _ => Subsingleton.elim _ _
    simp only [subMat, e1, Fin.prod_univ_one, h1, Nat.factorial_one, mul_one, Nat.cast_one,
      Real.sqrt_one, Complex.ofReal_one, div_one]
    have : ((Complex.normSq ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) : ℝ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      exact hU00
    exact_mod_cast this

open T6W312 E72W in
lemma small_case (m n : ℕ) (hnm : n ≤ m) (hm : m < 2) :
    P2 m n =
      ∑ k ∈ Finset.range (n + 1),
        poch ((m : ℝ) + k - 1) k / poch ((m : ℝ) + n) k *
          hyp2F1 k ((n : ℝ) - k + 1) (2 - (m : ℝ) - 2 * k) (-1) := by
  have hP : P2 m n = 1 := by
    unfold P2
    rw [dif_pos hnm]
    have hint : ∀ S : Cfg m n, ∫ U, (pU m n hnm (U : Matrix (Fin m) (Fin m) ℂ) S) ^ 2
        ∂(QAdvFew.PoQOracle.Supplement.haarU (Fin m)) = 1 := by
      intro S
      rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
        (fun U => by rw [pU_small m n hnm hm U S]; norm_num : ∀ U, _ = (1 : ℝ)))]
      simp
    rw [Finset.sum_congr rfl (fun S _ => hint S), Finset.sum_const, Finset.card_univ, card_Cfg]
    interval_cases m <;> interval_cases n <;> simp
  rw [hP]
  interval_cases m <;> interval_cases n <;>
    simp [Finset.sum_range_succ, hyp2F1, poch, ascPochhammer_succ_right] <;> norm_num

theorem solution (m n : ℕ) (hnm : n ≤ m) :
    BosonAntiConc.P2 m n =
      ∑ k ∈ Finset.range (n + 1),
        BosonAntiConc.poch ((m : ℝ) + k - 1) k / BosonAntiConc.poch ((m : ℝ) + n) k *
          BosonAntiConc.hyp2F1 k ((n : ℝ) - k + 1) (2 - (m : ℝ) - 2 * k) (-1) := by
  rcases lt_or_ge m 2 with hm | hm
  · exact small_case m n hnm hm
  · exact main_case m n hnm hm
