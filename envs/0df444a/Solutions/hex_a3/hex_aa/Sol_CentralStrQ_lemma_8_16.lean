-- Prove2me | solution 1 for CentralStrQ.lemma_8_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:20:10.70526+00:00
-- url     : https://prove2.me/submissions/6961c831-6f65-4324-8da1-439a84e38eed

import Mathlib
import Definitions.hex_b3.hex_c8.Def_CentralStrQ_Strings
import Definitions.hex_d5.hex_40.Def_CentralStrQ_LCPProfile
import Definitions.hex_28.hex_ac.Def_CentralStrQ_Supplement_TextArrays

set_option autoImplicit false

namespace CSQF11B
open CentralStrQ

theorem mapSym_length (s1 s2 x : ℕ) : (Supplement.mapSym s1 s2 x).length = Nat.clog s2 s1 := by
  simp [Supplement.mapSym]

theorem mapSym_inj (s1 x y : ℕ) (hx : x < s1) (hy : y < s1)
    (h : Supplement.mapSym s1 2 x = Supplement.mapSym s1 2 y) : x = y := by
  have hb : s1 ≤ 2 ^ Nat.clog 2 s1 := Nat.le_pow_clog (by norm_num) s1
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < Nat.clog 2 s1
  · have e := congrArg (fun L => L[Nat.clog 2 s1 - 1 - t]?) h
    simp only [Supplement.mapSym, List.getElem?_map, List.getElem?_range (by omega : Nat.clog 2 s1 - 1 - t < Nat.clog 2 s1)] at e
    simp only [Option.map_some, Option.some.injEq] at e
    rw [show Nat.clog 2 s1 - 1 - (Nat.clog 2 s1 - 1 - t) = t by omega] at e
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, e]
  · have h1 : x < 2 ^ t := lt_of_lt_of_le hx (hb.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : y < 2 ^ t := lt_of_lt_of_le hy (hb.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.testBit_eq_false_of_lt h1, Nat.testBit_eq_false_of_lt h2]

theorem take_flatMap {f : ℕ → List ℕ} {b : ℕ} (hf : ∀ x, (f x).length = b) :
    ∀ (L : List ℕ) (p : ℕ), (L.flatMap f).take (p * b) = (L.take p).flatMap f
  | [], p => by simp
  | a :: L, 0 => by simp
  | a :: L, p + 1 => by
    rw [List.flatMap_cons, List.take_succ_cons, List.flatMap_cons, List.take_append, hf a,
      List.take_of_length_le (by rw [hf a]; nlinarith), show (p + 1) * b - b = p * b by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel], take_flatMap hf L p]

theorem length_flatMap {f : ℕ → List ℕ} {b : ℕ} (hf : ∀ x, (f x).length = b) :
    ∀ (L : List ℕ), (L.flatMap f).length = L.length * b
  | [] => by simp
  | a :: L => by
    rw [List.flatMap_cons, List.length_append, hf a, length_flatMap hf L, List.length_cons]; ring

theorem flatMap_inj (s1 : ℕ) : ∀ (L1 L2 : List ℕ), (∀ x ∈ L1, x < s1) → (∀ x ∈ L2, x < s1) →
    L1.length = L2.length → L1.flatMap (Supplement.mapSym s1 2) = L2.flatMap (Supplement.mapSym s1 2) →
    L1 = L2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: L1, b :: L2, h1, h2, hl, he => by
    rw [List.flatMap_cons, List.flatMap_cons] at he
    have := List.append_inj he (by rw [mapSym_length, mapSym_length])
    have hab := mapSym_inj s1 a b (h1 a (by simp)) (h2 b (by simp)) this.1
    subst hab
    rw [flatMap_inj s1 L1 L2 (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx]))
      (by simpa using hl) this.2]

def X (ℓ : ℕ) (w : List ℕ) : List ℕ := increase 1 w ++ List.replicate (ℓ - w.length) 0

theorem X_length (ℓ : ℕ) (w : List ℕ) (hw : w.length ≤ ℓ) : (X ℓ w).length = ℓ := by
  simp [X, increase]; omega

theorem X_take (ℓ : ℕ) (w : List ℕ) (p : ℕ) (hp : p ≤ w.length) :
    (X ℓ w).take p = increase 1 (w.take p) := by
  unfold X increase
  rw [List.take_append, List.length_map, show p - w.length = 0 by omega, List.take_zero,
    List.append_nil, List.map_take]

theorem X_take_iff (ℓ : ℕ) (w u : List ℕ) (p : ℕ) (hu : p ≤ u.length) (hpl : p ≤ ℓ) :
    (X ℓ w).take p = (X ℓ u).take p ↔ w.take p = u.take p := by
  rw [X_take ℓ u p hu]
  constructor
  · intro h
    by_cases hw : p ≤ w.length
    · rw [X_take ℓ w p hw] at h
      exact List.map_injective_iff.2 (fun a b hab => by simpa using hab) h
    · exfalso
      have h0 : (0 : ℕ) ∈ (X ℓ w).take p := by
        unfold X
        rw [List.take_append, List.take_replicate]
        apply List.mem_append_right
        apply List.mem_replicate.2
        refine ⟨?_, rfl⟩
        simp only [increase, List.length_map]
        omega
      rw [h] at h0
      unfold increase at h0
      obtain ⟨a, _, ha⟩ := List.mem_map.1 h0
      omega
  · intro h
    have hw : p ≤ w.length := by
      have := congrArg List.length h
      simp at this; omega
    rw [X_take ℓ w p hw, h]

theorem strAt_map (W : List (List ℕ)) (F : List ℕ → List ℕ) (i : ℕ) (hi1 : 1 ≤ i)
    (hi : i ≤ W.length) : strAt (W.map F) i = F (strAt W i) := by
  unfold strAt
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega)]
  simp

theorem strAt_mem (W : List (List ℕ)) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ W.length) :
    strAt W i ∈ W := by
  unfold strAt
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

theorem lemma816 (σ ℓ : ℕ) (hσ : 2 ≤ σ) (W : List (List ℕ)) (A : List ℕ)
    (_hA : A.length = W.length - 1) (hW : ∀ w ∈ W, w.length ≤ ℓ ∧ ∀ x ∈ w, x < σ)
    (Q : List (List ℕ))
    (hQ : Q = W.map fun w =>
      Supplement.mapStr (σ + 1) 2 (increase 1 w ++ List.replicate (ℓ - w.length) 0))
    (j p : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ W.length) (hp : p ≤ (strAt W j).length) :
    profile A W j p = profile A Q j (p * Nat.clog 2 (σ + 1)) := by
  set b := Nat.clog 2 (σ + 1)
  have hf : ∀ x, (Supplement.mapSym (σ + 1) 2 x).length = b := fun x => mapSym_length _ _ x
  have hXs : ∀ w ∈ W, ∀ x ∈ X ℓ w, x < σ + 1 := by
    intro w hw x hx
    unfold X increase at hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      have := (hW w hw).2 y hy; omega
    · rw [List.eq_of_mem_replicate h]; omega
  have hQi : ∀ i, 1 ≤ i → i ≤ W.length →
      strAt Q i = (X ℓ (strAt W i)).flatMap (Supplement.mapSym (σ + 1) 2) := by
    intro i hi1 hi
    rw [hQ, strAt_map W _ i hi1 hi]; rfl
  have hjW := strAt_mem W j hj1 hj
  have hpl : p ≤ ℓ := le_trans hp (hW _ hjW).1
  have key : ∀ i, 1 ≤ i → i ≤ W.length →
      ((strAt W j).take p <+: strAt W i ↔ (strAt Q j).take (p * b) <+: strAt Q i) := by
    intro i hi1 hi
    have hiW := strAt_mem W i hi1 hi
    rw [hQi i hi1 hi, hQi j hj1 hj, List.prefix_iff_eq_take, List.prefix_iff_eq_take,
      take_flatMap hf, length_flatMap hf, List.length_take, List.length_take,
      X_length ℓ _ (hW _ hjW).1, min_eq_left hp, min_eq_left hpl, take_flatMap hf]
    constructor
    · intro h; rw [(X_take_iff ℓ (strAt W i) (strAt W j) p hp hpl).2 h.symm]
    · intro h
      have := flatMap_inj (σ + 1) _ _ (fun x hx => hXs _ hjW x (List.mem_of_mem_take hx))
        (fun x hx => hXs _ hiW x (List.mem_of_mem_take hx))
        (by rw [List.length_take, List.length_take, X_length ℓ _ (hW _ hjW).1,
          X_length ℓ _ (hW _ hiW).1]) h
      exact ((X_take_iff ℓ (strAt W i) (strAt W j) p hp hpl).1 this.symm).symm
  have hpred : prefixSpecialPred W j p = prefixSpecialPred Q j (p * b) := by
    unfold prefixSpecialPred prefixPred
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact key i hi.1 (by omega)
  unfold profile
  rw [hpred]

end CSQF11B

open CentralStrQ

theorem solution (σ ℓ : ℕ) (hσ : 2 ≤ σ) (W : List (List ℕ)) (A : List ℕ)
    (hA : A.length = W.length - 1) (hW : ∀ w ∈ W, w.length ≤ ℓ ∧ ∀ x ∈ w, x < σ)
    (Q : List (List ℕ))
    (hQ : Q = W.map fun w =>
      Supplement.mapStr (σ + 1) 2 (increase 1 w ++ List.replicate (ℓ - w.length) 0))
    (j p : ℕ) (hj1 : 1 ≤ j) (hj : j ≤ W.length) (hp : p ≤ (strAt W j).length) :
    profile A W j p = profile A Q j (p * Nat.clog 2 (σ + 1)) :=
  CSQF11B.lemma816 σ ℓ hσ W A hA hW Q hQ j p hj1 hj hp
