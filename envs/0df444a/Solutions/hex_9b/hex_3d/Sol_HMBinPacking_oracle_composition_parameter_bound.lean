-- Prove2me | solution 1 for HMBinPacking.oracle_composition_parameter_bound
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T13:20:02.584507+00:00
-- url     : https://prove2.me/submissions/9d7db5d5-268d-469a-87c6-5befb218ecbb

import Mathlib
import Definitions.hex_04.hex_93.Def_HMBinPacking_ILP
import Definitions.hex_85.hex_e4.Def_HMBinPacking_Encoding

open HMBinPacking
open ExponomialAssortment.FPTAS (encodeNat)

namespace PackingBudget

private theorem lengthTwo (I : Instance) : 2 ≤ inputLength I := by
  simp only [inputLength, encodeInstance, encodeNat, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate]
  omega

private def budget (d L c : ℕ) : ℕ := 2 ^ (d ^ (c * d)) * L ^ c

private theorem budgetMono {d L a b : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L) (hab : a ≤ b) :
    budget d L a ≤ budget d L b := by
  unfold budget
  gcongr <;> omega

private theorem budgetTwo {d L : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L) (c : ℕ) :
    2 ≤ budget d L c := by
  calc
    2 = budget d L 0 := by simp [budget]
    _ ≤ _ := budgetMono hd hL (Nat.zero_le _)

private theorem squareBudget {d L : ℕ} (hd : 1 ≤ d) (hL : 2 ≤ L) (c : ℕ) :
    budget d L c * budget d L c ≤ budget d L (2*c+2) := by
  have hLp : 1 ≤ L := by omega
  by_cases he : d = 1
  · subst d
    simp only [budget, one_pow]
    calc
      (2 ^ 1 * L ^ c) * (2 ^ 1 * L ^ c) = 2 * L ^ (2*c) * 2 := by
        rw [two_mul c, pow_add]
        ring
      _ ≤ (2 * L ^ (2*c)) * L ^ 2 := by
        gcongr
        exact hL.trans (Nat.le_self_pow (by decide) L)
      _ = 2 ^ 1 * L ^ (2*c+2) := by rw [pow_add]; ring
  · have hd2 : 2 ≤ d := by omega
    have hroom : 2 ≤ d ^ ((c+2)*d) :=
      hd2.trans (Nat.le_self_pow (by positivity) d)
    have he : d ^ (c*d) + d ^ (c*d) ≤ d ^ ((2*c+2)*d) := by
      calc
        _ = d ^ (c*d) * 2 := by omega
        _ ≤ d ^ (c*d) * d ^ ((c+2)*d) := Nat.mul_le_mul_left _ hroom
        _ = _ := by rw [← pow_add]; congr 1 <;> ring
    unfold budget
    calc
      _ = 2 ^ (d ^ (c*d) + d ^ (c*d)) * L ^ (c+c) := by rw [pow_add,pow_add]; ring
      _ ≤ 2 ^ (d ^ ((2*c+2)*d)) * L ^ (2*c+2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (Nat.pow_le_pow_right hLp (by omega))

private def Bounded (f : Instance → ℕ) : Prop :=
  ∃ c, ∀ I, f I ≤ budget I.d (inputLength I) c

private theorem boundedLe {f g : Instance → ℕ} (h : ∀ I, f I ≤ g I) (hg : Bounded g) :
    Bounded f := by
  obtain ⟨c,hc⟩ := hg
  exact ⟨c,fun I => (h I).trans (hc I)⟩

private theorem boundedPair {f g : Instance → ℕ} (hf : Bounded f) (hg : Bounded g) :
    ∃ c, ∀ I, f I ≤ budget I.d (inputLength I) c ∧ g I ≤ budget I.d (inputLength I) c := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨max a b, fun I =>
    ⟨(ha I).trans (budgetMono I.d_pos (lengthTwo I) (le_max_left _ _)),
     (hb I).trans (budgetMono I.d_pos (lengthTwo I) (le_max_right _ _))⟩⟩

private theorem boundedMul {f g : Instance → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun I => f I * g I) := by
  obtain ⟨c,hc⟩ := boundedPair hf hg
  exact ⟨_,fun I => (Nat.mul_le_mul (hc I).1 (hc I).2).trans (squareBudget I.d_pos (lengthTwo I) c)⟩

private theorem boundedAdd {f g : Instance → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun I => f I + g I) := by
  obtain ⟨c,hc⟩ := boundedPair hf hg
  refine ⟨2*c+2,fun I => ?_⟩
  let v := budget I.d (inputLength I) c
  have hv : 2 ≤ v := budgetTwo I.d_pos (lengthTwo I) c
  calc
    f I + g I ≤ v + v := Nat.add_le_add (hc I).1 (hc I).2
    _ = v * 2 := by omega
    _ ≤ v * v := Nat.mul_le_mul_left _ hv
    _ ≤ _ := squareBudget I.d_pos (lengthTwo I) c

private theorem boundedConst (k : ℕ) : Bounded (fun _ => k) := by
  have hsmall (a : ℕ) (h : a ≤ 2) : Bounded (fun _ => a) :=
    ⟨0,fun I => h.trans (budgetTwo I.d_pos (lengthTwo I) 0)⟩
  induction k with
  | zero => exact hsmall 0 (by decide)
  | succ k ih => exact boundedAdd ih (hsmall 1 (by decide))

private theorem boundedPow {f : Instance → ℕ} (h : Bounded f) (k : ℕ) :
    Bounded (fun I => f I ^ k) := by
  induction k with
  | zero => simpa using boundedConst 1
  | succ k ih => simpa only [pow_succ] using boundedMul ih h

private theorem boundedLength : Bounded inputLength := by
  refine ⟨1,fun I => ?_⟩
  unfold budget
  rw [pow_one]
  exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

private theorem boundedExp (k : ℕ) : Bounded (fun I => 2 ^ (k * (D I) ^ 3)) := by
  refine ⟨10*(k+1),fun I => ?_⟩
  let d := I.d
  let L := inputLength I
  have hd : 1 ≤ d := I.d_pos
  have hL : 2 ≤ L := lengthTwo I
  by_cases he : d = 1
  · have hI : I.d = 1 := he
    simp only [D,hI,one_pow,budget]
    apply (show 2 ^ (k * ((1+1)*1) ^ 3) ≤ L ^ (10*(k+1)) from ?_).trans
      (Nat.le_mul_of_pos_left _ (by decide))
    have hnum : k * ((1+1)*1)^3 ≤ 10*(k+1) := by norm_num <;> omega
    exact (Nat.pow_le_pow_left hL _).trans (Nat.pow_le_pow_right (by omega) hnum)
  · have hd2 : 2 ≤ d := by omega
    have hD : D I ≤ d ^ (3*d) := by
      change (d+1)*d^d ≤ _
      calc
        _ ≤ d^2*d^d := by gcongr; nlinarith
        _ = d^(2+d) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right hd (by omega)
    have hk : k ≤ d ^ (k*d) := by
      calc
        k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
        _ ≤ d ^ (k*d) := by gcongr <;> nlinarith
    have he' : k * (D I)^3 ≤ d ^ ((10*(k+1))*d) := by
      calc
        _ ≤ d^(k*d) * (d^(3*d))^3 := by gcongr
        _ = d^(k*d+3*d*3) := by rw [pow_add,pow_mul d (3*d) 3]
        _ ≤ _ := Nat.pow_le_pow_right hd (by nlinarith)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) he').trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < L) _))

private theorem boundedD : Bounded D := by
  apply boundedLe (g := fun I => 2 ^ (1*(D I)^3)) _ (boundedExp 1)
  intro I
  calc
    D I ≤ 2 ^ D I := (Nat.lt_two_pow_self).le
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by simp [Nat.le_self_pow (by decide : 3 ≠ 0) (D I)])

end PackingBudget

theorem solution (k p : ℕ) :
    ∃ c : ℕ, ∀ I : Instance,
      let d := I.d
      let L := inputLength I
      let σ := D I + 2 * L + 7
      let t := 2 ^ (k * (D I) ^ 3) * σ ^ k
      let s := 2 ^ (k * d ^ 3) * (L + t) ^ k
      (t + 1) * (s + L + t + σ + 1) ^ p ≤ 2 ^ (d ^ (c * d)) * L ^ c := by
  let σ (I : Instance) := D I + 2*inputLength I + 7
  let t (I : Instance) := 2 ^ (k * (D I) ^ 3) * (σ I) ^ k
  let s (I : Instance) := 2 ^ (k * I.d ^ 3) * (inputLength I + t I) ^ k
  open PackingBudget in
  have hσ : PackingBudget.Bounded σ := boundedAdd
    (boundedAdd boundedD (boundedMul (boundedConst 2) boundedLength)) (boundedConst 7)
  have ht : PackingBudget.Bounded t := PackingBudget.boundedMul
    (PackingBudget.boundedExp k) (PackingBudget.boundedPow hσ k)
  have hdexp : PackingBudget.Bounded (fun I => 2^(k*I.d^3)) := by
    apply PackingBudget.boundedLe (g := fun I => 2 ^ (k*(D I)^3)) _ (PackingBudget.boundedExp k)
    intro I
    have hd : I.d ≤ D I := by
      unfold D
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos I.d_pos _))
    gcongr <;> decide
  have hs : PackingBudget.Bounded s := PackingBudget.boundedMul hdexp
    (PackingBudget.boundedPow (PackingBudget.boundedAdd PackingBudget.boundedLength ht) k)
  exact PackingBudget.boundedMul (PackingBudget.boundedAdd ht (PackingBudget.boundedConst 1))
    (PackingBudget.boundedPow (PackingBudget.boundedAdd (PackingBudget.boundedAdd
      (PackingBudget.boundedAdd (PackingBudget.boundedAdd hs PackingBudget.boundedLength) ht) hσ)
        (PackingBudget.boundedConst 1)) p)
