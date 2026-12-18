-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P30.collectivePauli_delta
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T21:37:47.83479+00:00
-- url     : https://prove2.me/submissions/7b84fec4-64bf-44f2-98e6-55a72a18f9af
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2f.hex_68.Thm_QAlgorithms_Papers_Independent_Support50_P30_kLocalPauli_formulas
import Definitions.hex_08.hex_c3.Def_QAlgorithms_Papers_Independent_Support50_P30
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Support50.P30
namespace Moments
set_option maxHeartbeats 1400000
lemma moment0 (d : ℕ) (a : ℝ) :
    (∑ j : Fin d, (a - 2*(j.val:ℝ))) = -(d:ℝ)^2 + (d:ℝ)*a + (d:ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

lemma moment1 (d : ℕ) (a : ℝ) :
    (∑ j : Fin d, (a - 2*(j.val:ℝ))^2) = 4*(d:ℝ)^3/3 - 2*(d:ℝ)^2*a - 2*(d:ℝ)^2 + (d:ℝ)*a^2 + 2*(d:ℝ)*a + 2*(d:ℝ)/3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

lemma moment2 (d : ℕ) (a b : ℝ) :
    (∑ j : Fin d, ((a - 2*(j.val:ℝ))^2-b)/2) = 2*(d:ℝ)^3/3 - (d:ℝ)^2*a - (d:ℝ)^2 + (d:ℝ)*a^2/2 + (d:ℝ)*a - (d:ℝ)*b/2 + (d:ℝ)/3 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

lemma moment3 (d : ℕ) (a b : ℝ) :
    (∑ j : Fin d, (((a - 2*(j.val:ℝ))^2-b)/2)^2) = 4*(d:ℝ)^5/5 - 2*(d:ℝ)^4*a - 2*(d:ℝ)^4 + 2*(d:ℝ)^3*a^2 + 4*(d:ℝ)^3*a - 2*(d:ℝ)^3*b/3 + 4*(d:ℝ)^3/3 - (d:ℝ)^2*a^3 - 3*(d:ℝ)^2*a^2 + (d:ℝ)^2*a*b - 2*(d:ℝ)^2*a + (d:ℝ)^2*b + (d:ℝ)*a^4/4 + (d:ℝ)*a^3 - (d:ℝ)*a^2*b/2 + (d:ℝ)*a^2 - (d:ℝ)*a*b + (d:ℝ)*b^2/4 - (d:ℝ)*b/3 - 2*(d:ℝ)/15 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

lemma k1 (n w : ℕ) (h : w ≤ n) :
    krawtchouk n 1 w = (n:ℝ) - 2*w := by
  simp [krawtchouk,Finset.sum_range_succ,Nat.cast_sub h]
  ring
lemma k2 (n w : ℕ) (h : w ≤ n) :
    krawtchouk n 2 w = (((n:ℝ) - 2*w)^2 - n)/2 := by
  norm_num [krawtchouk,Finset.sum_range_succ,Nat.cast_choose_two,Nat.cast_sub h]
  ring
lemma kn (n w : ℕ) (h : w ≤ n) :
    krawtchouk n n w = (-1:ℝ)^w := by
  unfold krawtchouk
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_range.mpr (by omega))]
  · simp
  intro j hj hne
  rcases lt_or_gt_of_ne hne with a|a
  · simp [Nat.choose_eq_zero_of_lt (show n-w < n-j by omega)]
  · simp [Nat.choose_eq_zero_of_lt a]
lemma alt (d m : ℕ) : (∑ j : Fin d, (-1:ℝ)^(m+j.val)) = (-1:ℝ)^m * ((d%2:ℕ):ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    rw [pow_add]
    rcases Nat.even_or_odd d with h|h
    · rw [h.neg_one_pow, Nat.even_iff.mp h, show (d+1)%2=1 by have := Nat.even_iff.mp h;omega]
      simp
    · rw [h.neg_one_pow, Nat.odd_iff.mp h, show (d+1)%2=0 by have := Nat.odd_iff.mp h;omega]
      simp
lemma sqSign (k : ℕ) : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul];norm_num

lemma first (d : ℕ) (hd : 1 ≤ d) :
    (∑ j : Fin d, ((d:ℝ)-1-2*j.val)^2) - (∑ j : Fin d, ((d:ℝ)-1-2*j.val))^2 / d =
      2 * ((d+1).choose 3 : ℝ) := by
  rw [moment1,moment0,Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer_succ_eval,Nat.factorial]
  field_simp
  ring

lemma second (d : ℕ) (hd : 1 ≤ d) (b : ℝ) :
    (∑ j : Fin d, ((((d:ℝ)-1-2*j.val)^2-b)/2)^2) -
    (∑ j : Fin d, (((d:ℝ)-1-2*j.val)^2-b)/2)^2 / d =
      8/3 * ((d+2).choose 5 : ℝ) := by
  rw [moment3,moment2,Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer_succ_eval,Nat.factorial]
  field_simp
  ring

lemma vanishes {n k : ℕ} (h : n < k) (S : SchurFrame n) (m : Sector n) (chi : Matrix Bool Bool ℂ) :
    centeredDelta (commonBlock S m (collective n chi k)) = 0 := by
  have e : (Finset.univ : Finset (Fin n)).powersetCard k = ∅ := by
    rw [← Finset.card_eq_zero,Finset.card_powersetCard]
    simpa using Nat.choose_eq_zero_of_lt h
  simp [collective,e,centeredDelta,commonBlock,aggregate,schurCompression,deltaPair]

lemma last (d m : ℕ) (hd : 1 ≤ d) :
    (∑ j : Fin d, ((-1:ℝ)^(m+j.val))^2) - (∑ j : Fin d, (-1:ℝ)^(m+j.val))^2 / d =
    ((d:ℝ)^2 - 1 + (((d-1)%2:ℕ):ℝ)) / d := by
  simp only [sqSign,alt,mul_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (d%2=0 ∧ (d-1)%2=1) ∨ (d%2=1 ∧ (d-1)%2=0) := by omega
  rcases h with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> push_cast <;> field_simp <;> ring

end Moments
open Moments
set_option maxHeartbeats 900000

theorem solution {n : ℕ} (S : SchurFrame n) (m : Sector n)
    (chi : Matrix Bool Bool ℂ) (hchi : chi ∈ ({pauliX, pauliY, pauliZ} : Set _)) :
    centeredDelta (commonBlock S m (collective n chi 1)) =
        2 * (((blockDim n m + 1).choose 3 : ℕ) : ℝ) ∧
    centeredDelta (commonBlock S m (collective n chi 2)) =
        (8 / 3 : ℝ) * (((blockDim n m + 2).choose 5 : ℕ) : ℝ) ∧
    centeredDelta (commonBlock S m (collective n chi n)) =
        ((blockDim n m : ℝ) ^ 2 - 1 + ((n % 2 : ℕ) : ℝ)) / (blockDim n m : ℝ) := by
  let d := blockDim n m
  have hm : 2*m.val ≤ n := by have := m.isLt;omega
  have hd : 1 ≤ d := by unfold d blockDim; omega
  have hj (j : Fin d) : m.val + j.val ≤ n := by have h : j.val < n - 2*m.val + 1 := j.isLt;omega
  have he (j : Fin d) : (n:ℝ) - 2*(↑(m.val+j.val):ℝ) = (d:ℝ)-1-2*j.val := by
    unfold d blockDim
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hm]
    push_cast
    ring
  have red (k : ℕ) (hk : k ≤ n) := (kLocalPauli_formulas k hk S m chi hchi).2.2.2
  refine ⟨?_,?_,?_⟩
  · by_cases h : 1 ≤ n
    · rw [red 1 h]
      have e (j : Fin d) := (k1 n _ (hj j)).trans (he j)
      simp only [e]
      exact first d hd
    · rw [vanishes (by omega)]
      rw [Nat.choose_eq_zero_of_lt (show blockDim n m + 1 < 3 by unfold blockDim;omega)]
      simp
  · by_cases h : 2 ≤ n
    · rw [red 2 h]
      have e (j : Fin d) : krawtchouk n 2 (m.val+j.val) = (((d:ℝ)-1-2*j.val)^2-n)/2 := by
        rw [k2 n _ (hj j),he]
      simp only [e]
      exact second d hd n
    · rw [vanishes (by omega)]
      rw [Nat.choose_eq_zero_of_lt (show blockDim n m + 2 < 5 by unfold blockDim;omega)]
      simp
  · rw [red n le_rfl]
    have e (j : Fin d) := kn n _ (hj j)
    simp only [e]
    have r := last d m.val hd
    rw [show (d-1)%2=n%2 by unfold d blockDim;omega] at r
    exact r

end
