-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.CLSPPAD.eval_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:51:02.737626+00:00
-- url     : https://prove2.me/submissions/3ce9a54b-35b6-4b13-95b7-949a9099ab39

import Definitions.hex_a7.hex_d5.Def_NetworkEquilibriumCLS_LinearNash_CLSPPAD
import Definitions.hex_94.hex_d2.Def_NadlerCLS_Circ
import Definitions.hex_65.hex_f9.Def_NadlerCLS_l1

set_option autoImplicit false
open Turing.MultiTapeTM

namespace CLSPPADSpec
open NetworkEquilibriumCLS.LinearNash.CLSPPAD NadlerCLS

open NetworkEquilibriumCLS.LinearNash hiding encNat encInt encRat encList

local notation "mNat" => NetworkEquilibriumCLS.LinearNash.encNat
local notation "mInt" => NetworkEquilibriumCLS.LinearNash.encInt
local notation "mRat" => NetworkEquilibriumCLS.LinearNash.encRat
local notation "mList" => NetworkEquilibriumCLS.LinearNash.encList

/-! ### Correctness of the readers -/

theorem ofBits_bits (n : ℕ) : ofBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [ofBits]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [ofBits]
    · rw [Nat.bits_append_bit _ _ (fun hn => by simp_all)]
      simp only [ofBits, List.foldr_cons] at ih ⊢
      rw [ih]

theorem rNat_enc (n : ℕ) (rest : List Bool) : rNat (mNat n ++ rest) = (n, rest) := by
  have hk : (mNat n ++ rest).idxOf false = n.bits.length := by
    simp only [NetworkEquilibriumCLS.LinearNash.encNat, List.append_assoc, List.cons_append]
    rw [List.idxOf_append_of_notMem (by simp)]
    simp
  simp only [rNat, hk]
  have hd : (mNat n ++ rest).drop (n.bits.length + 1) = n.bits ++ rest := by
    simp [NetworkEquilibriumCLS.LinearNash.encNat, List.drop_append]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hd, List.take_left' rfl, ofBits_bits]
  · simp only
    rw [← List.drop_drop, hd, List.drop_left' rfl]

theorem rInt_enc (z : ℤ) (rest : List Bool) : rInt (mInt z ++ rest) = (z, rest) := by
  simp only [rInt, NetworkEquilibriumCLS.LinearNash.encInt, List.cons_append, List.tail_cons, List.headD_cons, rNat_enc]
  refine Prod.ext ?_ rfl
  by_cases h : z < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

theorem rRat_enc (q : ℚ) (rest : List Bool) : rRat (mRat q ++ rest) = (q, rest) := by
  simp only [rRat, NetworkEquilibriumCLS.LinearNash.encRat, List.append_assoc, rInt_enc, rNat_enc]
  refine Prod.ext ?_ rfl
  exact Rat.num_div_den q

/-- The tuple form of a gate. -/
def repr : ArithmeticGate → Gt
  | .input i => (0, i, 0, 0)
  | .constant r => (1, 0, 0, r)
  | .add a b => (2, a, b, 0)
  | .sub a b => (3, a, b, 0)
  | .mul a b => (4, a, b, 0)
  | .minimum a b => (5, a, b, 0)
  | .maximum a b => (6, a, b, 0)
  | .test a b => (7, a, b, 0)

theorem rGate_enc (g : ArithmeticGate) (rest : List Bool) :
    rGate (gateCode g ++ rest) = (repr g, rest) := by
  cases g <;> simp [gateCode, rGate, repr, rNat_enc, rRat_enc, List.append_assoc]

theorem rItems_enc {α β : Type} (rd : List Bool → α × List Bool) (code : β → List Bool)
    (rp : β → α) (hrd : ∀ b rest, rd (code b ++ rest) = (rp b, rest)) (xs : List β)
    (rest : List Bool) (hlen : xs.length ≤ (xs.flatMap code ++ rest).length) :
    rItems rd xs.length (xs.flatMap code ++ rest) = (xs.map rp, rest) := by
  have key : ∀ (ys : List β) (L : List Bool) (acc : List α), L.length = ys.length →
      L.foldl (fun st _ => (st.1 ++ [(rd st.2).1], (rd st.2).2)) (acc, ys.flatMap code ++ rest) =
        (acc ++ ys.map rp, rest) := by
    intro ys
    induction ys with
    | nil => intro L acc hL; simp_all
    | cons y ys ih =>
      intro L acc hL
      cases L with
      | nil => simp at hL
      | cons b L =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hL
        simp only [List.foldl_cons, List.flatMap_cons, List.append_assoc, hrd, List.map_cons]
        rw [ih L _ hL]
        simp
  unfold rItems
  rw [key]
  · simp
  · simp only [List.length_take]
    omega

theorem rList_enc {α β : Type} (rd : List Bool → α × List Bool) (code : β → List Bool)
    (rp : β → α) (hrd : ∀ b rest, rd (code b ++ rest) = (rp b, rest))
    (hne : ∀ b, code b ≠ []) (xs : List β) (rest : List Bool) :
    rList rd (mList code xs ++ rest) = (xs.map rp, rest) := by
  unfold rList
  simp only [NetworkEquilibriumCLS.LinearNash.encList, List.append_assoc, rNat_enc]
  apply rItems_enc rd code rp hrd
  have : xs.length ≤ (xs.flatMap code).length := by
    rw [List.length_flatMap]
    induction xs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := List.length_pos_iff.mpr (hne y)
      omega
  simp only [List.length_append]
  omega

theorem encNat_ne (n : ℕ) : mNat n ≠ [] := by simp [NetworkEquilibriumCLS.LinearNash.encNat]

theorem gateCode_ne (g : ArithmeticGate) : gateCode g ≠ [] := by
  cases g <;> simp [gateCode, NetworkEquilibriumCLS.LinearNash.encNat]

theorem encRat_ne (q : ℚ) : mRat q ≠ [] := by simp [NetworkEquilibriumCLS.LinearNash.encRat, NetworkEquilibriumCLS.LinearNash.encInt]

/-- Rational gate evaluation, mirroring `gateEval`. -/
def gevQ (xs prior : List ℚ) : ArithmeticGate → ℚ
  | .input i => xs.getD i 0
  | .constant r => r
  | .add a b => prior.getD a 0 + prior.getD b 0
  | .sub a b => prior.getD a 0 - prior.getD b 0
  | .mul a b => prior.getD a 0 * prior.getD b 0
  | .minimum a b => min (prior.getD a 0) (prior.getD b 0)
  | .maximum a b => max (prior.getD a 0) (prior.getD b 0)
  | .test a b => if prior.getD b 0 < prior.getD a 0 then 1 else 0

def vq (xs : List ℚ) (gs : List ArithmeticGate) : List ℚ :=
  gs.foldl (fun prior g => prior ++ [gevQ xs prior g]) []

def cq (gs : List ArithmeticGate) : List (Bool × ℕ) :=
  gs.foldl (fun prior g => prior ++ [gateComplexity prior g]) []

theorem vq_snoc (xs : List ℚ) (gs : List ArithmeticGate) (g : ArithmeticGate) :
    vq xs (gs ++ [g]) = vq xs gs ++ [gevQ xs (vq xs gs) g] := by
  simp [vq, List.foldl_append]

theorem cq_snoc (gs : List ArithmeticGate) (g : ArithmeticGate) :
    cq (gs ++ [g]) = cq gs ++ [gateComplexity (cq gs) g] := by
  simp [cq, List.foldl_append]

theorem vq_length (xs : List ℚ) (gs : List ArithmeticGate) : (vq xs gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vq_snoc, ih]

theorem cq_length (gs : List ArithmeticGate) : (cq gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [cq_snoc, ih]

theorem getD_snoc {α : Type} (l : List α) (x d : α) (a : ℕ) :
    (l ++ [x]).getD a d = if a < l.length then l.getD a d else if a = l.length then x else d := by
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · subst h2; simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem getD_ge {α : Type} (l : List α) (d : α) (a : ℕ) (h : l.length ≤ a) : l.getD a d = d :=
  List.getD_eq_default _ _ h

/-! ### The size predicate -/

/-- `PP Q W v e`: `v * Q^e` is an integer and `|v| ≤ 2^(e W)`. -/
def PP (Q W : ℕ) (v : ℚ) (e : ℕ) : Prop := (∃ z : ℤ, v * (Q : ℚ) ^ e = z) ∧ |v| ≤ 2 ^ (e * W)

section PPlemmas
variable {Q W : ℕ}

theorem PP_mono {v : ℚ} {e e' : ℕ} (h : PP Q W v e) (he : e ≤ e') : PP Q W v e' := by
  obtain ⟨⟨z, hz⟩, hb⟩ := h
  refine ⟨⟨z * (Q : ℤ) ^ (e' - e), ?_⟩, hb.trans ?_⟩
  · have : (Q : ℚ) ^ e' = (Q : ℚ) ^ e * (Q : ℚ) ^ (e' - e) := by
      rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, hz]; push_cast; ring
  · exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ he)

theorem PP_zero (e : ℕ) : PP Q W 0 e := ⟨⟨0, by simp⟩, by simp⟩

theorem PP_one (e : ℕ) : PP Q W 1 e :=
  ⟨⟨(Q : ℤ) ^ e, by simp⟩, by simp; exact one_le_pow₀ (by norm_num)⟩

theorem PP_add (hW : 1 ≤ W) {u v : ℚ} {e : ℕ} (hu : PP Q W u e) (hv : PP Q W v e) :
    PP Q W (u + v) (e + 1) := by
  obtain ⟨⟨z1, h1⟩, b1⟩ := hu
  obtain ⟨⟨z2, h2⟩, b2⟩ := hv
  refine ⟨⟨(z1 + z2) * Q, ?_⟩, ?_⟩
  · rw [pow_succ]; push_cast; rw [← h1, ← h2]; ring
  · calc |u + v| ≤ |u| + |v| := abs_add_le u v
      _ ≤ 2 ^ (e * W) + 2 ^ (e * W) := add_le_add b1 b2
      _ = 2 ^ (e * W) * 2 := by ring
      _ ≤ 2 ^ (e * W) * 2 ^ W := by
        gcongr; calc (2 : ℚ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
      _ = 2 ^ ((e + 1) * W) := by rw [← pow_add]; congr 1; ring

theorem PP_neg {v : ℚ} {e : ℕ} (hv : PP Q W v e) : PP Q W (-v) e := by
  obtain ⟨⟨z, h⟩, b⟩ := hv
  exact ⟨⟨-z, by push_cast; rw [← h]; ring⟩, by rwa [abs_neg]⟩

theorem PP_sub (hW : 1 ≤ W) {u v : ℚ} {e : ℕ} (hu : PP Q W u e) (hv : PP Q W v e) :
    PP Q W (u - v) (e + 1) := by
  rw [sub_eq_add_neg]; exact PP_add hW hu (PP_neg hv)

theorem PP_mul {u v : ℚ} {e1 e2 : ℕ} (hu : PP Q W u e1) (hv : PP Q W v e2) :
    PP Q W (u * v) (e1 + e2) := by
  obtain ⟨⟨z1, h1⟩, b1⟩ := hu
  obtain ⟨⟨z2, h2⟩, b2⟩ := hv
  refine ⟨⟨z1 * z2, ?_⟩, ?_⟩
  · push_cast; rw [← h1, ← h2, pow_add]; ring
  · rw [abs_mul, add_mul, pow_add]
    exact mul_le_mul b1 b2 (abs_nonneg _) (by positivity)

theorem PP_min {u v : ℚ} {e : ℕ} (hu : PP Q W u e) (hv : PP Q W v e) : PP Q W (min u v) e := by
  rcases min_choice u v with h | h <;> rw [h] <;> assumption

theorem PP_max {u v : ℚ} {e : ℕ} (hu : PP Q W u e) (hv : PP Q W v e) : PP Q W (max u v) e := by
  rcases max_choice u v with h | h <;> rw [h] <;> assumption

end PPlemmas

theorem getD_mem_or_zero (l : List ℚ) (i : ℕ) : l.getD i 0 ∈ l ∨ l.getD i 0 = 0 := by
  by_cases h : i < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; exact List.getD_eq_default _ _ (by omega)

theorem pow_mul_le (ta M j : ℕ) (h : ta ≤ M) : 2 ^ ta * j ≤ 2 ^ M * j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h)

theorem gate_step {Q W : ℕ} (hW : 1 ≤ W) (xs : List ℚ) (hx : ∀ r ∈ xs, PP Q W r 1)
    (c : List (Bool × ℕ)) (p : List ℚ) (j : ℕ)
    (hp : ∀ a, PP Q W (p.getD a 0) (2 ^ (c.getD a (false, 0)).2 * j))
    (hf : ∀ a, (c.getD a (false, 0)).1 = false → PP Q W (p.getD a 0) 1)
    (g : ArithmeticGate) (hg : ∀ r, g = .constant r → PP Q W r 1) :
    PP Q W (gevQ xs p g) (2 ^ (gateComplexity c g).2 * (j + 1)) ∧
      ((gateComplexity c g).1 = false → PP Q W (gevQ xs p g) 1) := by
  have hpos : ∀ t : ℕ, 1 ≤ 2 ^ t := fun t => Nat.one_le_two_pow
  -- binary gates with max depth
  have hbin : ∀ (a b : ℕ) (v : ℚ), (PP Q W (p.getD a 0) (2 ^ max (c.getD a (false, 0)).2
      (c.getD b (false, 0)).2 * j) → PP Q W (p.getD b 0) (2 ^ max (c.getD a (false, 0)).2
      (c.getD b (false, 0)).2 * j) → PP Q W v (2 ^ max (c.getD a (false, 0)).2
      (c.getD b (false, 0)).2 * j + 1)) →
      PP Q W v (2 ^ max (c.getD a (false, 0)).2 (c.getD b (false, 0)).2 * (j + 1)) := by
    intro a b v h
    refine PP_mono (h (PP_mono (hp a) (pow_mul_le _ _ _ (le_max_left _ _)))
      (PP_mono (hp b) (pow_mul_le _ _ _ (le_max_right _ _)))) ?_
    have := hpos (max (c.getD a (false, 0)).2 (c.getD b (false, 0)).2)
    rw [Nat.mul_succ]; omega
  cases g with
  | input i =>
    refine ⟨?_, fun h => by simp [gateComplexity] at h⟩
    simp only [gevQ, gateComplexity, pow_zero, one_mul]
    rcases getD_mem_or_zero xs i with h | h
    · exact PP_mono (hx _ h) (by omega)
    · rw [h]; exact PP_zero _
  | constant r =>
    have := hg r rfl
    refine ⟨?_, fun _ => this⟩
    simp only [gevQ, gateComplexity, pow_zero, one_mul]
    exact PP_mono this (by omega)
  | add a b =>
    refine ⟨?_, fun h => by simp [gateComplexity] at h⟩
    simp only [gevQ, gateComplexity, ← List.getD_eq_getElem?_getD]
    exact hbin a b _ (fun h1 h2 => PP_add hW h1 h2)
  | sub a b =>
    refine ⟨?_, fun h => by simp [gateComplexity] at h⟩
    simp only [gevQ, gateComplexity, ← List.getD_eq_getElem?_getD]
    exact hbin a b _ (fun h1 h2 => PP_sub hW h1 h2)
  | minimum a b =>
    refine ⟨?_, fun h => by simp [gateComplexity] at h⟩
    simp only [gevQ, gateComplexity, ← List.getD_eq_getElem?_getD]
    exact hbin a b _ (fun h1 h2 => PP_mono (PP_min h1 h2) (by omega))
  | maximum a b =>
    refine ⟨?_, fun h => by simp [gateComplexity] at h⟩
    simp only [gevQ, gateComplexity, ← List.getD_eq_getElem?_getD]
    exact hbin a b _ (fun h1 h2 => PP_mono (PP_max h1 h2) (by omega))
  | test a b =>
    refine ⟨?_, fun h => by simp [gateComplexity] at h⟩
    simp only [gevQ]
    split_ifs
    · exact PP_one _
    · exact PP_zero _
  | mul a b =>
    refine ⟨?_, fun h => by simp [gateComplexity] at h⟩
    simp only [gevQ, gateComplexity, ← List.getD_eq_getElem?_getD]
    have ha := hp a
    have hb := hp b
    have hM := hpos (max (c.getD a (false, 0)).2 (c.getD b (false, 0)).2)
    have h1 := pow_mul_le (c.getD a (false, 0)).2 (max (c.getD a (false, 0)).2
      (c.getD b (false, 0)).2) j (le_max_left _ _)
    have h2 := pow_mul_le (c.getD b (false, 0)).2 (max (c.getD a (false, 0)).2
      (c.getD b (false, 0)).2) j (le_max_right _ _)
    by_cases hfl : ((c.getD a (false, 0)).1 && (c.getD b (false, 0)).1) = true
    · rw [if_pos hfl]
      refine PP_mono (PP_mul ha hb) ?_
      rw [pow_succ]
      nlinarith
    · rw [if_neg hfl, Nat.add_zero]
      simp only [Bool.and_eq_true, not_and_or, Bool.not_eq_true] at hfl
      rcases hfl with hfa | hfb
      · refine PP_mono (PP_mul (hf a hfa) hb) ?_
        rw [Nat.mul_succ]; omega
      · refine PP_mono (PP_mul ha (hf b hfb)) ?_
        rw [Nat.mul_succ]; omega

theorem bound {Q W : ℕ} (hW : 1 ≤ W) (xs : List ℚ) (hx : ∀ r ∈ xs, PP Q W r 1) :
    ∀ gs : List ArithmeticGate, (∀ r, ArithmeticGate.constant r ∈ gs → PP Q W r 1) →
      (∀ a, PP Q W ((vq xs gs).getD a 0) (2 ^ ((cq gs).getD a (false, 0)).2 * gs.length)) ∧
      (∀ a, ((cq gs).getD a (false, 0)).1 = false → PP Q W ((vq xs gs).getD a 0) 1) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; simp [vq, cq, PP_zero]
  | append_singleton gs g ih =>
    intro hc
    obtain ⟨ih1, ih2⟩ := ih (fun r hr => hc r (List.mem_append_left _ hr))
    have hst := gate_step hW xs hx (cq gs) (vq xs gs) gs.length ih1 ih2 g
      (fun r hr => hc r (by simp [hr]))
    simp only [vq_snoc, cq_snoc, List.length_append, List.length_singleton]
    constructor
    · intro a
      rw [getD_snoc, getD_snoc, vq_length, cq_length]
      split_ifs with h1 h2
      · exact PP_mono (ih1 a) (Nat.mul_le_mul_left _ (by omega))
      · exact hst.1
      · exact PP_zero _
    · intro a
      rw [getD_snoc, getD_snoc, vq_length, cq_length]
      split_ifs with h1 h2
      · exact ih2 a
      · exact hst.2
      · intro _; exact PP_zero _


/-! ### The budget does not change the gates of small depth -/


def vc (K : ℕ) (xs : List ℚ) (gs : List ArithmeticGate) : List ℚ :=
  gs.foldl (fun prior g => prior ++ [capv K (gevQ xs prior g)]) []

theorem vc_snoc (K : ℕ) (xs : List ℚ) (gs : List ArithmeticGate) (g : ArithmeticGate) :
    vc K xs (gs ++ [g]) = vc K xs gs ++ [capv K (gevQ xs (vc K xs gs) g)] := by
  simp [vc, List.foldl_append]

theorem vc_length (K : ℕ) (xs : List ℚ) (gs : List ArithmeticGate) :
    (vc K xs gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vc_snoc, ih]

theorem gev_congr (xs : List ℚ) (c : List (Bool × ℕ)) (p1 p2 : List ℚ) (S : ℕ)
    (g : ArithmeticGate) (hS : 2 ^ (gateComplexity c g).2 ≤ S)
    (h : ∀ a, 2 ^ (c.getD a (false, 0)).2 ≤ S → p1.getD a 0 = p2.getD a 0) :
    gevQ xs p1 g = gevQ xs p2 g := by
  have hle : ∀ t t' : ℕ, t ≤ t' → 2 ^ t' ≤ S → 2 ^ t ≤ S := fun t t' ht h' =>
    (Nat.pow_le_pow_right (by norm_num) ht).trans h'
  cases g with
  | input i => rfl
  | constant r => rfl
  | add a b =>
    simp only [gateComplexity, ← List.getD_eq_getElem?_getD] at hS
    simp only [gevQ]
    rw [h a (hle _ _ (le_max_left _ _) hS), h b (hle _ _ (le_max_right _ _) hS)]
  | sub a b =>
    simp only [gateComplexity, ← List.getD_eq_getElem?_getD] at hS
    simp only [gevQ]
    rw [h a (hle _ _ (le_max_left _ _) hS), h b (hle _ _ (le_max_right _ _) hS)]
  | minimum a b =>
    simp only [gateComplexity, ← List.getD_eq_getElem?_getD] at hS
    simp only [gevQ]
    rw [h a (hle _ _ (le_max_left _ _) hS), h b (hle _ _ (le_max_right _ _) hS)]
  | maximum a b =>
    simp only [gateComplexity, ← List.getD_eq_getElem?_getD] at hS
    simp only [gevQ]
    rw [h a (hle _ _ (le_max_left _ _) hS), h b (hle _ _ (le_max_right _ _) hS)]
  | test a b =>
    simp only [gateComplexity, ← List.getD_eq_getElem?_getD] at hS
    simp only [gevQ]
    rw [h a (hle _ _ (le_max_left _ _) hS), h b (hle _ _ (le_max_right _ _) hS)]
  | mul a b =>
    simp only [gateComplexity, ← List.getD_eq_getElem?_getD] at hS
    simp only [gevQ]
    rw [h a (hle _ _ ((le_max_left _ _).trans (Nat.le_add_right _ _)) hS),
      h b (hle _ _ ((le_max_right _ _).trans (Nat.le_add_right _ _)) hS)]

theorem budget (K S : ℕ) (xs : List ℚ) : ∀ gs : List ArithmeticGate,
    (∀ a < gs.length, 2 ^ ((cq gs).getD a (false, 0)).2 ≤ S →
      |(vq xs gs).getD a 0| ≤ 2 ^ K ∧ (((vq xs gs).getD a 0).den : ℚ) ≤ 2 ^ K) →
    ∀ a, 2 ^ ((cq gs).getD a (false, 0)).2 ≤ S → (vc K xs gs).getD a 0 = (vq xs gs).getD a 0 := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _ a _; simp [vc, vq]
  | append_singleton gs g ih =>
    intro hfit
    have hfit' : ∀ a < gs.length, 2 ^ ((cq gs).getD a (false, 0)).2 ≤ S →
        |(vq xs gs).getD a 0| ≤ 2 ^ K ∧ (((vq xs gs).getD a 0).den : ℚ) ≤ 2 ^ K := by
      intro a ha hS
      have := hfit a (by simp; omega)
      simp only [vq_snoc, cq_snoc, getD_snoc, vq_length, cq_length, if_pos ha] at this
      exact this hS
    have ih' := ih hfit'
    intro a hS
    simp only [vc_snoc, vq_snoc, cq_snoc, getD_snoc, vq_length, cq_length, vc_length] at hS ⊢
    split_ifs at hS ⊢ with h1 h2
    · exact ih' a hS
    · have hj := hfit gs.length (by simp)
      simp only [vq_snoc, cq_snoc, getD_snoc, vq_length, cq_length, lt_irrefl, if_false,
        if_true] at hj
      have hfj := hj hS
      rw [gev_congr xs (cq gs) (vc K xs gs) (vq xs gs) S g hS ih']
      unfold capv
      rw [if_pos hfj]
    · rfl

section Final

/-! ### Real values and the rational fold -/

theorem getD_cast (l : List ℚ) (i : ℕ) :
    ((l.map (fun q : ℚ => (q : ℝ)))[i]?).getD 0 = ((l.getD i 0 : ℚ) : ℝ) := by
  rw [List.getElem?_map, List.getD_eq_getElem?_getD]
  cases l[i]? <;> simp

theorem gateEval_cast (xs prior : List ℚ) (g : ArithmeticGate) :
    gateEval (xs.map (fun q : ℚ => (q : ℝ))) (prior.map (fun q : ℚ => (q : ℝ))) g =
      ((gevQ xs prior g : ℚ) : ℝ) := by
  cases g with
  | input i => simp only [gateEval, gevQ, getD_cast]
  | constant r => rfl
  | add a b => simp only [gateEval, gevQ, getD_cast]; push_cast; rfl
  | sub a b => simp only [gateEval, gevQ, getD_cast]; push_cast; rfl
  | mul a b => simp only [gateEval, gevQ, getD_cast]; push_cast; rfl
  | minimum a b => simp only [gateEval, gevQ, getD_cast, Rat.cast_min]
  | maximum a b => simp only [gateEval, gevQ, getD_cast, Rat.cast_max]
  | test a b =>
    simp only [gateEval, gevQ, getD_cast, Rat.cast_lt]
    split_ifs <;> simp

theorem values_cast (xs : List ℚ) (gs : List ArithmeticGate) :
    gs.foldl (fun prior g => prior ++ [gateEval (xs.map (fun q : ℚ => (q : ℝ))) prior g]) [] =
      (vq xs gs).map (fun q : ℚ => (q : ℝ)) := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih =>
    rw [List.foldl_append, ih, vq_snoc]
    simp [gateEval_cast]

theorem raw_repr (xs prior : List ℚ) (g : ArithmeticGate) : raw xs prior (repr g) = gevQ xs prior g := by
  cases g <;> simp [raw, repr, gevQ]

theorem evalAll_eq (K : ℕ) (xs : List ℚ) (gs : List ArithmeticGate) :
    evalAll K xs (gs.map repr) = vc K xs gs := by
  unfold evalAll vc
  rw [List.foldl_map]
  congr 1
  funext prior g
  simp [estep, raw_repr]

/-! ### Sizes -/

theorem mNat_len (n : ℕ) : (mNat n).length = 2 * n.size + 1 := by
  simp [NetworkEquilibriumCLS.LinearNash.encNat, Nat.size_eq_bits_len]
  ring

theorem mRat_len (r : ℚ) :
    (mRat r).length = 2 * r.num.natAbs.size + 2 * r.den.size + 3 := by
  simp [NetworkEquilibriumCLS.LinearNash.encRat, NetworkEquilibriumCLS.LinearNash.encInt, mNat_len]
  ring

theorem den_lt_len (r : ℚ) : r.den < 2 ^ (mRat r).length := by
  calc r.den < 2 ^ r.den.size := Nat.lt_size_self _
    _ ≤ 2 ^ (mRat r).length := Nat.pow_le_pow_right (by norm_num) (by rw [mRat_len]; omega)

theorem abs_le_len (r : ℚ) : |r| ≤ 2 ^ (mRat r).length := by
  have h1 : |r| ≤ (r.num.natAbs : ℚ) := by
    have e : (r.num.natAbs : ℚ) = |r| * r.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
      simp
    rw [e]
    have : (1 : ℚ) ≤ r.den := by exact_mod_cast r.den_pos
    nlinarith [abs_nonneg r]
  have h2 : r.num.natAbs < 2 ^ (mRat r).length := by
    calc r.num.natAbs < 2 ^ r.num.natAbs.size := Nat.lt_size_self _
      _ ≤ 2 ^ (mRat r).length := Nat.pow_le_pow_right (by norm_num) (by rw [mRat_len]; omega)
  have h3 : (r.num.natAbs : ℚ) ≤ 2 ^ (mRat r).length := by exact_mod_cast h2.le
  linarith

theorem prod_den_le (l : List ℚ) :
    (l.map (fun r => r.den)).prod ≤ 2 ^ ((l.map (fun r => (mRat r).length)).sum) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (den_lt_len r).le ih

def constOf : ArithmeticGate → List ℚ
  | .constant r => [r]
  | _ => []

def consts (gs : List ArithmeticGate) : List ℚ := gs.flatMap constOf

theorem mem_consts {gs : List ArithmeticGate} {r : ℚ} (h : ArithmeticGate.constant r ∈ gs) :
    r ∈ consts gs := by
  unfold consts
  rw [List.mem_flatMap]
  exact ⟨_, h, by simp [constOf]⟩

theorem consts_sum (gs : List ArithmeticGate) :
    ((consts gs).map (fun r => (mRat r).length)).sum ≤ (gs.flatMap gateCode).length := by
  induction gs with
  | nil => simp [consts]
  | cons g gs ih =>
    simp only [consts, List.flatMap_cons, List.map_append, List.sum_append,
      List.length_append] at ih ⊢
    have : ((constOf g).map (fun r => (mRat r).length)).sum ≤ (gateCode g).length := by
      cases g <;> simp [constOf, gateCode]
    omega

theorem xs_sum (xs : List ℚ) :
    (xs.map (fun r => (mRat r).length)).sum ≤ (mList mRat xs).length := by
  simp [NetworkEquilibriumCLS.LinearNash.encList, List.length_flatMap]

theorem length_le_flatMap {β : Type} (code : β → List Bool) (hne : ∀ b, code b ≠ [])
    (xs : List β) : xs.length ≤ (xs.flatMap code).length := by
  rw [List.length_flatMap]
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := List.length_pos_iff.mpr (hne y)
    omega

theorem den_le_of_PP {Q W : ℕ} (hQ : 1 ≤ Q) {v : ℚ} {e : ℕ} (h : PP Q W v e) :
    v.den ≤ Q ^ e := by
  obtain ⟨⟨z, hz⟩, _⟩ := h
  have hm : (0 : ℤ) < (Q : ℤ) ^ e := by positivity
  have hv : v = Rat.divInt z ((Q : ℤ) ^ e) := by
    rw [Rat.divInt_eq_div, ← hz]
    push_cast
    field_simp
  have hd := Rat.den_dvd z ((Q : ℤ) ^ e)
  rw [← hv] at hd
  have := Int.le_of_dvd hm hd
  exact_mod_cast this

/-! ### Assembly -/

theorem ofFn_getD {outs : ℕ} (l : List ℕ) (hl : l.length = outs) (f : ℕ → ℚ) :
    List.ofFn (fun j : Fin outs => f (l.getD j 0)) = l.map f := by
  subst hl
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem E_spec (C : Circ) (ins outs : ℕ) (hC : C.Valid ins outs) (x : Fin ins → ℚ) :
    ∃ q : Fin outs → ℚ, E (encCirc C ++ encVector x) = encVector q ∧
      ∀ j, (q j : ℝ) = C.eval (rpt x) j := by
  set xsL := List.ofFn x with hxsL
  set w := encCirc C ++ encVector x with hw
  set n := w.length with hn
  set K := n ^ 3 with hK
  set L := C.gates.length with hL
  set S := (mList gateCode C.gates).length with hS
  -- parsing
  have hE : E w = printL (C.outputs.map (fun o => (vc K xsL C.gates).getD o 0)) := by
    have h1 : rList rGate w = (C.gates.map repr, mList mNat C.outputs ++ encVector x) := by
      rw [hw, encCirc, List.append_assoc]
      exact rList_enc rGate gateCode repr rGate_enc gateCode_ne _ _
    have h2 : rList rNat (mList mNat C.outputs ++ encVector x) = (C.outputs, encVector x) := by
      have := rList_enc rNat mNat id rNat_enc encNat_ne C.outputs (encVector x)
      simpa using this
    have h3 : rList rRat (encVector x) = (xsL, []) := by
      have := rList_enc rRat mRat id rRat_enc encRat_ne xsL []
      simpa [encVector] using this
    simp only [E, h1, h2, h3, ← hn, ← hK, evalAll_eq]
  -- sizes
  have hnS : S + (mList mRat xsL).length ≤ n := by
    have hv : encVector x = mList mRat xsL := rfl
    rw [hn, hw, encCirc, hv]
    simp only [List.length_append]
    omega
  have hLS : L ≤ (C.gates.flatMap gateCode).length := length_le_flatMap gateCode gateCode_ne _
  have hSflat : (mNat L).length + (C.gates.flatMap gateCode).length = S := by
    rw [hS, hL]; simp [NetworkEquilibriumCLS.LinearNash.encList]
  have hn1 : 1 ≤ n := by
    have := mNat_len L
    omega
  set R := consts C.gates ++ xsL with hR
  have hsumR : (R.map (fun r => (mRat r).length)).sum ≤ n := by
    have := consts_sum C.gates
    have := xs_sum xsL
    simp only [hR, List.map_append, List.sum_append]
    omega
  set Q := (R.map (fun r => r.den)).prod with hQ
  have hQ1 : 1 ≤ Q := by
    show 0 < Q
    apply List.prod_pos
    intro a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    exact r.den_pos
  have hQn : Q ≤ 2 ^ n :=
    (prod_den_le R).trans (Nat.pow_le_pow_right (by norm_num) hsumR)
  have hPR : ∀ r ∈ R, PP Q n r 1 := by
    intro r hr
    constructor
    · have hd : r.den ∣ Q := List.dvd_prod (List.mem_map.mpr ⟨r, hr, rfl⟩)
      obtain ⟨k, hk⟩ := hd
      refine ⟨r.num * k, ?_⟩
      rw [pow_one, hk]
      push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num]
    · have hle : (mRat r).length ≤ n := by
        exact (List.le_sum_of_mem (List.mem_map.mpr ⟨r, hr, rfl⟩)).trans hsumR
      calc |r| ≤ 2 ^ (mRat r).length := abs_le_len r
        _ ≤ 2 ^ (1 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbd := (bound hn1 xsL (fun r hr => hPR r (List.mem_append_right _ hr)) C.gates
    (fun r hr => hPR r (List.mem_append_left _ (mem_consts hr)))).1
  have hfit : ∀ a < C.gates.length, 2 ^ ((cq C.gates).getD a (false, 0)).2 ≤ S →
      |(vq xsL C.gates).getD a 0| ≤ 2 ^ K ∧ (((vq xsL C.gates).getD a 0).den : ℚ) ≤ 2 ^ K := by
    intro a _ ha
    have hP := hbd a
    have he : 2 ^ ((cq C.gates).getD a (false, 0)).2 * C.gates.length ≤ n * n :=
      Nat.mul_le_mul (by omega) (by omega)
    constructor
    · calc |(vq xsL C.gates).getD a 0|
          ≤ 2 ^ (2 ^ ((cq C.gates).getD a (false, 0)).2 * C.gates.length * n) := hP.2
        _ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by
            rw [hK]; calc _ ≤ n * n * n := Nat.mul_le_mul_right _ he
              _ = n ^ 3 := by ring)
    · have hden := den_le_of_PP hQ1 hP
      have : ((vq xsL C.gates).getD a 0).den ≤ 2 ^ K := by
        calc _ ≤ Q ^ (2 ^ ((cq C.gates).getD a (false, 0)).2 * C.gates.length) := hden
          _ ≤ (2 ^ n) ^ (2 ^ ((cq C.gates).getD a (false, 0)).2 * C.gates.length) :=
            Nat.pow_le_pow_left hQn _
          _ = 2 ^ (n * (2 ^ ((cq C.gates).getD a (false, 0)).2 * C.gates.length)) := by
            rw [← pow_mul]
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by
            rw [hK]; calc _ ≤ n * (n * n) := Nat.mul_le_mul_left _ he
              _ = n ^ 3 := by ring)
      exact_mod_cast this
  have hout : ∀ o ∈ C.outputs, (vc K xsL C.gates).getD o 0 = (vq xsL C.gates).getD o 0 := by
    intro o ho
    apply budget K S xsL C.gates hfit
    have := (hC.2.2 o ho).2
    simpa [Circ.complexities, cq, List.getD_eq_getElem?_getD] using this
  refine ⟨fun j => (vq xsL C.gates).getD (C.outputs.getD j 0) 0, ?_, ?_⟩
  · rw [hE, encVector, ofFn_getD C.outputs hC.2.1 (fun o => (vq xsL C.gates).getD o 0),
      List.map_congr_left hout]
    rfl
  · intro j
    have hrpt : List.ofFn (rpt x) = xsL.map (fun q : ℚ => (q : ℝ)) := by
      rw [hxsL, List.map_ofFn]; rfl
    simp only [Circ.eval, Circ.values, hrpt, values_cast, getD_cast, List.getD_eq_getElem?_getD]

end Final

/-! ### The CLS instance code -/

def circOf (C : CLSInstance) : Circ := ⟨C.gates, List.ofFn C.output⟩

theorem encCLS_eq (C : CLSInstance) :
    encCLS C = encCirc (circOf C) ++ (mRat C.epsilon ++ mRat C.lipschitz) := by
  simp [encCLS, encCirc, circOf, List.append_assoc]

theorem parse_eq (C : CLSInstance) :
    rList rNat (rList rGate (encCLS C)).2 = (List.ofFn C.output, mRat C.epsilon ++ mRat C.lipschitz) := by
  rw [encCLS_eq]
  unfold encCirc circOf
  rw [List.append_assoc, rList_enc rGate gateCode repr rGate_enc gateCode_ne]
  simpa using rList_enc rNat mNat id rNat_enc encNat_ne (List.ofFn C.output)
    (mRat C.epsilon ++ mRat C.lipschitz)

theorem epsOf_eq (C : CLSInstance) : epsOf (encCLS C) = C.epsilon := by
  unfold epsOf
  rw [parse_eq, rRat_enc]

theorem lipOf_eq (C : CLSInstance) : lipOf (encCLS C) = C.lipschitz := by
  unfold lipOf
  rw [parse_eq, rRat_enc]
  have := rRat_enc C.lipschitz []
  simpa using congrArg Prod.fst this

theorem pre_eq (C : CLSInstance) : pre (encCLS C) = encCirc (circOf C) := by
  unfold pre
  rw [parse_eq, encCLS_eq]
  simp

theorem circOf_valid (C : CLSInstance) (hC : C.Valid) : (circOf C).Valid 3 4 := by
  obtain ⟨-, -, hg, ho⟩ := hC
  refine ⟨hg, by simp [circOf], ?_⟩
  intro o hmem
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
  simpa [Circ.complexities, circOf] using ho j

theorem evq_spec (C : CLSInstance) (hC : C.Valid) (x : Fin 3 → ℚ) (j : Fin 4) :
    ((clipQ ((evq (encCLS C) (List.ofFn x)).getD j.val 0) : ℚ) : ℝ) =
      circuitOutputs C (fun i => (x i : ℝ)) j := by
  obtain ⟨q, hq, hqe⟩ := E_spec (circOf C) 3 4 (circOf_valid C hC) x
  have h1 : evq (encCLS C) (List.ofFn x) = List.ofFn q := by
    unfold evq
    rw [pre_eq]
    change (rList rRat (E (encCirc (circOf C) ++ encVector x))).1 = _
    rw [hq]
    have := rList_enc rRat mRat id rRat_enc encRat_ne (List.ofFn q) []
    simpa [encVector] using congrArg Prod.fst this
  rw [h1]
  have h2 : (List.ofFn q).getD j.val 0 = q j := by fin_cases j <;> rfl
  rw [h2]
  unfold clipQ
  push_cast
  rw [hqe j]
  unfold circuitOutputs clip Circ.eval Circ.values circOf rpt
  simp
  fin_cases j <;> rfl

set_option maxHeartbeats 2000000 in
theorem M_bound (C : CLSInstance) (hε : 0 < C.epsilon) (hL : 0 < C.lipschitz) :
    C.lipschitz * (36 * C.lipschitz + 12) ≤
      C.epsilon * (ContiguousCake597.Approximate.MEM.Mof (encCLS C) : ℚ) := by
  have hs : 2 * C.lipschitz.num.natAbs.size + 2 * C.epsilon.den.size + 6 ≤ (encCLS C).length := by
    have h1 := mRat_len C.epsilon
    have h2 := mRat_len C.lipschitz
    rw [encCLS_eq]
    simp only [List.length_append]
    omega
  set L := C.lipschitz with hLdef
  set ε := C.epsilon with hεdef
  set A := L.num.natAbs with hAdef
  set e := ε.den with hedef
  clear_value A e L ε
  have hA : A < 2 ^ A.size := Nat.lt_size_self A
  have he : e < 2 ^ e.size := Nat.lt_size_self e
  have hnat : 48 * A * A * e ≤ ContiguousCake597.Approximate.MEM.Mof (encCLS C) := by
    unfold ContiguousCake597.Approximate.MEM.Mof
    calc 48 * A * A * e ≤ 64 * 2 ^ A.size * 2 ^ A.size * 2 ^ e.size := by
          gcongr <;> omega
      _ = 2 ^ (6 + A.size + A.size + e.size) := by rw [pow_add, pow_add, pow_add]; norm_num
      _ ≤ 2 ^ (2 * (encCLS C).length + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hnum : (0 : ℤ) < L.num := Rat.num_pos.mpr hL
  have hAq : (A : ℚ) = (L.num : ℚ) := by
    rw [hAdef, Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnum)]
  have hLA : L ≤ (A : ℚ) := by
    rw [hAq, ← Rat.mul_den_eq_num]
    have : (1 : ℚ) ≤ L.den := by exact_mod_cast L.den_pos
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * L.den := mul_le_mul_of_nonneg_left this hL.le
  have hA1 : (1 : ℚ) ≤ A := by
    rw [hAq]; exact_mod_cast hnum
  have hεe : (1 : ℚ) ≤ ε * e := by
    rw [hedef, Rat.mul_den_eq_num]
    exact_mod_cast Rat.num_pos.mpr hε
  have hM : ((48 * A * A * e : ℕ) : ℚ) ≤ (ContiguousCake597.Approximate.MEM.Mof (encCLS C) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hM
  have hAA : (A : ℚ) ≤ A * A := le_mul_of_one_le_right (by positivity) hA1
  have hA0 : (0 : ℚ) ≤ 48 * A * A := by positivity
  calc L * (36 * L + 12) ≤ A * (36 * A + 12) :=
        mul_le_mul hLA (by linarith) (by linarith) (by linarith)
    _ = 36 * (A * A) + 12 * A := by ring
    _ ≤ 48 * A * A := by linarith
    _ ≤ 48 * A * A * (ε * e) := le_mul_of_one_le_right hA0 hεe
    _ = ε * (48 * A * A * e) := by ring
    _ ≤ ε * (ContiguousCake597.Approximate.MEM.Mof (encCLS C) : ℚ) :=
        mul_le_mul_of_nonneg_left hM hε.le

end CLSPPADSpec

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.CLSPPAD in
theorem solution (C : CLSInstance) (hC : C.Valid) :
    epsOf (encCLS C) = C.epsilon ∧ lipOf (encCLS C) = C.lipschitz ∧
    C.lipschitz * (36 * C.lipschitz + 12) ≤
      C.epsilon * (ContiguousCake597.Approximate.MEM.Mof (encCLS C) : ℚ) ∧
    ∀ (x : Fin 3 → ℚ) (j : Fin 4),
      ((clipQ ((evq (encCLS C) (List.ofFn x)).getD j.val 0) : ℚ) : ℝ) =
        circuitOutputs C (fun i => (x i : ℝ)) j :=
  ⟨CLSPPADSpec.epsOf_eq C, CLSPPADSpec.lipOf_eq C, CLSPPADSpec.M_bound C hC.1 hC.2.1,
    CLSPPADSpec.evq_spec C hC⟩
