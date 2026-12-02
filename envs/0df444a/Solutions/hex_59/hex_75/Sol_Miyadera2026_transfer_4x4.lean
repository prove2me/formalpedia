-- Prove2me | solution 1 for Miyadera2026.transfer_4x4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:08:55.49402+00:00
-- url     : https://prove2.me/submissions/cdf39d07-c081-486a-a59f-52b6747e6e2b

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
namespace Miyadera2026
open Finset Matrix

private theorem transfer_det (z x : ℂ) (hz : z ≠ 0) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - matT z).det =
      x ^ 4 - x ^ 2 - (z + z⁻¹) * x - 1 := by
  have h : x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - matT z =
      !![x, -z, -z⁻¹, 0; 0, x, -z⁻¹, 0; -z, 0, x, -z⁻¹; -z, 0, 0, x] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.smul_apply, smul_eq_mul, matT, stTrans, stRun, stSign]
  rw [h, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def]
  field_simp
  ring

private def encodeState : Bool → Bool → Fin 4
  | true, false => 0
  | true, true => 1
  | false, false => 2
  | false, true => 3

@[simp] private theorem encode_sign (b r : Bool) : stSign (encodeState b r) = b := by
  cases b <;> cases r <;> rfl

@[simp] private theorem encode_run (b r : Bool) :
    stRun (encodeState b r) = if r then 2 else 1 := by
  cases b <;> cases r <;> rfl

private theorem state_ext {a b : Fin 4} (hs : stSign a = stSign b) (hr : stRun a = stRun b) :
    a = b := by
  fin_cases a <;> fin_cases b <;> simp_all [stSign, stRun]

private def encodeWord {n : ℕ} (e : Fin (n + 1) → Bool) : Fin (n + 1) → Fin 4 :=
  Fin.cons (encodeState (e 0) false)
    (fun j => encodeState (e j.succ) (decide (e j.castSucc = e j.succ)))

private def decodeWord {n : ℕ} (p : Fin n → Fin 4) : Fin n → Bool := fun j => stSign (p j)

@[simp] private theorem decode_encode {n : ℕ} (e : Fin (n + 1) → Bool) :
    decodeWord (encodeWord e) = e := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [decodeWord, encodeWord]

private def ValidPath {n : ℕ} (p : Fin (n + 1) → Fin 4) : Prop :=
  stRun (p 0) = 1 ∧ ∀ j : Fin n, stTrans (p j.castSucc) (p j.succ)

private instance {n : ℕ} (p : Fin (n + 1) → Fin 4) : Decidable (ValidPath p) := by
  unfold ValidPath
  infer_instance

private theorem encode_valid {n : ℕ} {e : Fin (n + 1) → Bool} (he : IsAdmissible e) :
    ValidPath (encodeWord e) := by
  have hs (j : Fin (n + 1)) : stSign (encodeWord e j) = e j :=
    congrFun (decode_encode e) j
  refine ⟨by simp [encodeWord], fun j => ?_⟩
  unfold stTrans
  rw [hs, hs]
  by_cases h : e j.castSucc = e j.succ
  · left
    refine ⟨?_, h.symm, by simp [encodeWord, h]⟩
    revert h
    cases n with
    | zero => exact Fin.elim0 j
    | succ n =>
        refine Fin.cases (fun _ => ?_) (fun k hnext => ?_) j
        · simp [encodeWord]
        · have hh : e k.castSucc.castSucc ≠ e k.castSucc.succ := fun hk =>
            he k.castSucc.castSucc (Nat.add_lt_add_right k.isLt 2) ⟨hk, hnext⟩
          simp [encodeWord, Fin.castSucc_succ, hh]
  · right
    exact ⟨Ne.symm h, by simp [encodeWord, h]⟩

private theorem trans_run {a b : Fin 4} (h : stTrans a b) :
    stRun b = if stSign a = stSign b then 2 else 1 := by
  rcases h with ⟨_, hsign, hrun⟩ | ⟨hsign, hrun⟩
  · simpa [hsign] using hrun
  · simpa [Ne.symm hsign] using hrun

private theorem decode_admissible {n : ℕ} {p : Fin (n + 1) → Fin 4} (hp : ValidPath p) :
    IsAdmissible (decodeWord p) := by
  intro j hj h
  let k : Fin n := ⟨j.val, by omega⟩
  let l : Fin n := ⟨j.val + 1, by omega⟩
  have h₁ : stSign (p k.castSucc) = stSign (p k.succ) := h.1
  have h₂ : stSign (p l.castSucc) = stSign (p l.succ) := h.2
  have hr : stRun (p l.castSucc) = 2 := by
    change stRun (p k.succ) = 2
    simpa [h₁] using trans_run (hp.2 k)
  rcases hp.2 l with hstep | hstep
  · exact (by decide : (2 : ℕ) ≠ 1) (hr.symm.trans hstep.1)
  · exact hstep.1 h₂.symm

private theorem encode_decode {n : ℕ} {p : Fin (n + 1) → Fin 4} (hp : ValidPath p) :
    encodeWord (decodeWord p) = p := by
  funext j
  apply state_ext (congrFun (decode_encode (decodeWord p)) j)
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa [encodeWord] using hp.1.symm
  · by_cases h : stSign (p k.castSucc) = stSign (p k.succ) <;>
      simpa [encodeWord, decodeWord, h] using (trans_run (hp.2 k)).symm

private theorem sum_words {α R : Type*} [Fintype α] [AddCommMonoid R] {n : ℕ}
    (f : (Fin (n + 1) → α) → R) :
    (∑ p, f p) = ∑ a : α, ∑ q : Fin n → α, f (Fin.cons a q) := by
  calc
    (∑ p, f p) = ∑ s : α × (Fin n → α), f (Fin.cons s.1 s.2) :=
      (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => α) _ f fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type _

private noncomputable def pathWeight (z : ℂ) {n : ℕ} (p : Fin (n + 1) → Fin 4) : ℂ :=
  ∏ j : Fin n, matT z (p j.castSucc) (p j.succ)

private theorem pathWeight_cons_cons (z : ℂ) {n : ℕ} (a b : Fin 4) (q : Fin n → Fin 4) :
    pathWeight z (Fin.cons a (Fin.cons b q)) = matT z a b * pathWeight z (Fin.cons b q) := by
  simp [pathWeight, Fin.prod_univ_succ, Fin.castSucc_succ]

private theorem sum_pathWeight (z : ℂ) (n : ℕ) (a : Fin 4) :
    (∑ q : Fin n → Fin 4, pathWeight z (Fin.cons a q)) =
      ((matT z ^ n) *ᵥ fun _ => 1) a := by
  induction n generalizing a with
  | zero => simp [pathWeight]
  | succ n ih =>
      rw [sum_words]
      simp only [pathWeight_cons_cons, ← Finset.mul_sum, ih, pow_succ', ← Matrix.mulVec_mulVec]
      rfl

private theorem matE_mulVec_sign (v : Fin 4 → ℂ) (a : Fin 4) :
    (matE *ᵥ v) a = (sgn (stSign a) : ℂ) * v a := by
  rw [matE, Matrix.mulVec_diagonal]
  fin_cases a <;> norm_num [sgn, stSign]

private theorem sum_markedPathWeight (z : ℂ) (n : ℕ) (a : Fin 4) (i : Fin (n + 1)) :
    (∑ q : Fin n → Fin 4, pathWeight z (Fin.cons a q) *
      (sgn (stSign ((Fin.cons a q : Fin (n + 1) → Fin 4) i)) : ℂ)) =
      ((matT z ^ i.val) *ᵥ (matE *ᵥ ((matT z ^ (n - i.val)) *ᵥ fun _ => 1))) a := by
  have atZero (m : ℕ) (b : Fin 4) :
      (∑ q : Fin m → Fin 4, pathWeight z (Fin.cons b q) *
        (sgn (stSign ((Fin.cons b q : Fin (m + 1) → Fin 4) 0)) : ℂ)) =
        ((matT z ^ (0 : Fin (m + 1)).val) *ᵥ
          (matE *ᵥ ((matT z ^ (m - (0 : Fin (m + 1)).val)) *ᵥ fun _ => 1))) b := by
    simp only [Fin.cons_zero, ← Finset.sum_mul, sum_pathWeight, Fin.val_zero, pow_zero,
      Matrix.one_mulVec, Nat.sub_zero, matE_mulVec_sign]
    exact mul_comm _ _
  induction n generalizing a with
  | zero =>
      rw [Fin.fin_one_eq_zero i]
      exact atZero 0 a
  | succ n ih =>
      refine Fin.cases (atZero (n + 1) a) (fun k => ?_) i
      have hsub : n + 1 - k.succ.val = n - k.val := by simp
      rw [hsub, Fin.val_succ, pow_succ', ← Matrix.mulVec_mulVec, sum_words]
      change _ = ∑ b : Fin 4, matT z a b *
        ((matT z ^ k.val) *ᵥ (matE *ᵥ ((matT z ^ (n - k.val)) *ᵥ fun _ => 1))) b
      apply Finset.sum_congr rfl
      intro b _
      simp only [pathWeight_cons_cons, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
      rw [ih]

private theorem initial_weight (z : ℂ) {a : Fin 4} (h : stRun a = 1) :
    vecA z a = z ^ sgn (stSign a) := by
  fin_cases a <;> simp_all [vecA, stRun, stSign, sgn]

private theorem initial_weight_zero (z : ℂ) {a : Fin 4} (h : stRun a ≠ 1) :
    vecA z a = 0 := by
  fin_cases a <;> simp_all [vecA, stRun]

private theorem transition_weight (z : ℂ) {a b : Fin 4} (h : stTrans a b) :
    matT z a b = z ^ sgn (stSign b) := by
  cases hb : stSign b <;> simp [matT, h, hb, sgn]

private theorem zpow_sum_weights {ι : Type*} (z : ℂ) (hz : z ≠ 0) (s : Finset ι)
    (f : ι → ℤ) : z ^ (∑ i ∈ s, f i) = ∏ i ∈ s, z ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ hz, ih]

private theorem weight_valid (z : ℂ) (hz : z ≠ 0) {n : ℕ} {p : Fin (n + 1) → Fin 4}
    (hp : ValidPath p) :
    vecA z (p 0) * pathWeight z p = z ^ surplus (decodeWord p) := by
  have hprod : pathWeight z p = ∏ j : Fin n, z ^ sgn (stSign (p j.succ)) := by
    apply Finset.prod_congr rfl
    intro j _
    exact transition_weight z (hp.2 j)
  rw [initial_weight z hp.1, hprod, surplus, zpow_sum_weights z hz, Fin.prod_univ_succ]
  rfl

private theorem weight_invalid (z : ℂ) {n : ℕ} {p : Fin (n + 1) → Fin 4}
    (hp : ¬ ValidPath p) : vecA z (p 0) * pathWeight z p = 0 := by
  by_cases h : stRun (p 0) = 1
  · have hstep : ∃ j : Fin n, ¬ stTrans (p j.castSucc) (p j.succ) := by
      by_contra! hh
      exact hp ⟨h, hh⟩
    obtain ⟨j, hj⟩ := hstep
    have hw : pathWeight z p = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [matT, hj])
    rw [hw, mul_zero]
  · rw [initial_weight_zero z h, zero_mul]

private theorem transfer_sum (n : ℕ) (i : Fin (n + 1)) (z : ℂ) (hz : z ≠ 0) :
    G (n + 1) i z =
      vecA z ⬝ᵥ ((matT z ^ i.val * matE * matT z ^ (n - i.val)) *ᵥ fun _ => 1) := by
  let f (p : Fin (n + 1) → Fin 4) :=
    vecA z (p 0) * (pathWeight z p * (sgn (stSign (p i)) : ℂ))
  calc
    G (n + 1) i z = ∑ p ∈ univ.filter ValidPath, f p := by
      unfold G
      refine Finset.sum_bij (fun e _ => encodeWord e) ?_ ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨mem_univ _, encode_valid (mem_filter.mp he).2⟩
      · intro e _ e' _ h
        simpa using congrArg decodeWord h
      · intro p hp
        have hv := (mem_filter.mp hp).2
        exact ⟨decodeWord p, mem_filter.mpr ⟨mem_univ _, decode_admissible hv⟩, encode_decode hv⟩
      · intro e he
        have h := weight_valid z hz (encode_valid (mem_filter.mp he).2)
        rw [decode_encode] at h
        have hs : stSign (encodeWord e i) = e i := congrFun (decode_encode e) i
        simp only [f, hs, ← mul_assoc, h]
        exact mul_comm _ _
    _ = ∑ p, f p := by
      apply Finset.sum_subset (filter_subset _ _)
      intro p _ hp
      have hv : ¬ ValidPath p := by simpa using hp
      simp only [f, ← mul_assoc, weight_invalid z hv, zero_mul]
    _ = _ := by
      rw [sum_words]
      simp only [f, Fin.cons_zero, ← Finset.mul_sum, sum_markedPathWeight, dotProduct,
        ← Matrix.mulVec_mulVec]

theorem _root_.solution (n : ℕ) (i : Fin n) (z : ℂ) (hz : z ≠ 0) :
    G n i z = vecA z ⬝ᵥ ((matT z ^ i.val * matE * matT z ^ (n - 1 - i.val)) *ᵥ fun _ => 1) ∧
    ∀ x : ℂ, (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - matT z).det =
      x ^ 4 - x ^ 2 - (z + z⁻¹) * x - 1 := by
  refine ⟨?_, fun x => transfer_det z x hz⟩
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => simpa using transfer_sum n i z hz

end Miyadera2026
