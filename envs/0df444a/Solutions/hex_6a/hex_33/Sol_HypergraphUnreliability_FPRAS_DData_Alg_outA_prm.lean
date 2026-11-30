-- Prove2me | solution 1 for HypergraphUnreliability.FPRAS.DData.Alg.outA_prm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:06:43.16333+00:00
-- url     : https://prove2.me/submissions/1755425b-8309-42aa-837c-f098b7b3ff42

import Mathlib
import Definitions.hex_c7.hex_e9.Def_HypergraphUnreliability_FPRAS_DiscreteAlg

open Turing.MultiTapeTM

namespace HypergraphUnreliability.FPRAS.DData.Alg

open Parse PT

/-! ### Correctness -/

lemma draw_eq (coins : List Bool) (pos q : ℕ) :
    draw coins pos q = bitsValue (fun i => coins.getD i false) pos q := by
  induction q with
  | zero => simp [draw, bitsValue]
  | succ q ih =>
    unfold draw at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, bitsValue, Finset.sum_range_succ]
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      split_ifs
      · rw [← pow_succ']; congr 1; omega
      · simp
    · simp only [show q + 1 - 1 - q = 0 by omega, pow_zero]
      cases coins.getD (pos + q) false <;> simp

lemma flat2 {β : Type} (m : ℕ) (h : ℕ → β) :
    (List.range m).flatMap (fun e => ([false, true] : List Bool).map (fun c => h (2 * e + c.toNat)))
      = (List.range (2 * m)).map h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (m + 1) = 2 * m + 2 by ring,
      List.range_add]
    simp [List.range_succ]

lemma flat3 {β : Type} (a m : ℕ) (g : ℕ → β) :
    (List.range a).flatMap (fun s => (List.range m).flatMap (fun e =>
      ([false, true] : List Bool).map (fun c => g (s * (2 * m) + 2 * e + c.toNat))))
      = (List.range (a * (2 * m))).map g := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, show (a + 1) * (2 * m) = a * (2 * m) + 2 * m by
      ring, List.range_add, List.map_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    congr 1
    have := flat2 m (fun j => g (a * (2 * m) + j))
    simp only [add_assoc] at this ⊢
    rw [this]
    rfl

lemma idx_mod (s e m : ℕ) (c : Bool) (he : e < m) :
    (s * (2 * m) + 2 * e + c.toNat) % (2 * m) / 2 = e ∧
      decide ((s * (2 * m) + 2 * e + c.toNat) % 2 = 1) = c := by
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  have h1 : (s * (2 * m) + 2 * e + c.toNat) % (2 * m) = 2 * e + c.toNat := by
    rw [show s * (2 * m) + 2 * e + c.toNat = (2 * e + c.toNat) + (2 * m) * s by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h2 : (s * (2 * m) + 2 * e + c.toNat) % 2 = c.toNat := by
    rw [show s * (2 * m) + 2 * e + c.toNat = c.toNat + 2 * (s * m + e) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by rw [h1]; omega, ?_⟩
  rw [h2]; cases c <;> simp

lemma evA_eq (d : RawData) (B : ℕ) (coins : List Bool) (off : ℕ) :
    evA (prmOf d B, coins) off = evList d (fun i => coins.getD i false) off := by
  unfold evList
  have h1 : evA (prmOf d B, coins) off = (List.range (L d * (2 * m d))).map (fun k =>
    (((d.2.1.map (fun ed => (ed.1, keep d ed.2.1 ed.2.2))).getD (k % (2 * m d) / 2) ([], 0)).1,
      ((d.2.1.map (fun ed => (ed.1, keep d ed.2.1 ed.2.2))).getD (k % (2 * m d) / 2) ([], 0)).2,
      decide (k % 2 = 1), draw coins (off + k * Q d) (Q d))) := rfl
  rw [h1, ← flat3]
  · apply List.flatMap_congr
    intro s _
    apply List.flatMap_congr
    intro e he
    rw [List.mem_range] at he
    apply List.map_congr_left
    intro c _
    obtain ⟨h1, h2⟩ := idx_mod s e (m d) c he
    simp only [h1, h2, draw_eq]
    have hlt : e < d.2.1.length := he
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getD_eq_getElem _ _ hlt,
      List.getElem_map]

/-- The integer chain state read as the rational chain state. -/
def Φ (q : ℕ) (st : List ℕ × ℕ × ℕ) : List ℕ × ℚ := (st.1, (st.2.1 : ℚ) / 2 ^ (q * st.2.2))

lemma step_Φ (q a b : ℕ) (st : List ℕ × ℕ × ℕ) (ev : Ev) :
    step q a b (Φ q st) ev = Φ q (stepA a b st ev) := by
  unfold step stepA Φ
  dsimp only
  split_ifs
  · simp only [Prod.mk.injEq, true_and]
    push_cast
    rw [show q * (st.2.2 + 1) = q * st.2.2 + q by ring, pow_add]
    field_simp
  · rfl
  · rfl

lemma foldl_Φ (q a b : ℕ) (l : List Ev) (st : List ℕ × ℕ × ℕ) :
    l.foldl (step q a b) (Φ q st) = Φ q (l.foldl (stepA a b) st) := by
  induction l generalizing st with
  | nil => rfl
  | cons ev l ih => simp only [List.foldl_cons, step_Φ, ih]

lemma runChain_Φ (d : RawData) (a b : ℕ) (ω : ℕ → Bool) (off : ℕ) :
    runChain d a b ω off = Φ (Q d) (chainA (((a, b), evList d ω off), List.range (n d))) := by
  unfold runChain chainA
  rw [← foldl_Φ]
  congr 1
  simp [Φ]

lemma pairA_eq (d : RawData) (B : ℕ) (coins : List Bool) (a b off : ℕ) :
    pairA (prmOf d B, coins) a b off = pairValue d a b (fun i => coins.getD i false) off := by
  show finish (Q d) (chainA (((a, b), evA (prmOf d B, coins) off), List.range (n d))) = _
  rw [evA_eq]
  unfold pairValue
  rw [runChain_Φ]
  rfl

lemma sampleA_eq (d : RawData) (B : ℕ) (coins : List Bool) (off : ℕ) :
    sampleA (prmOf d B, coins) off = sampleValue d (fun i => coins.getD i false) off := by
  unfold sampleA sampleValue
  simp only [pairA_eq]
  rfl

lemma evList_off (d : RawData) (ω : ℕ → Bool) (h : chainBits d = 0) (off off' : ℕ) :
    evList d ω off = evList d ω off' := by
  unfold chainBits events at h
  rcases Nat.mul_eq_zero.mp h with h | h
  · rcases Nat.mul_eq_zero.mp h with h | h
    · simp [evList, h]
    · have : m d = 0 := by omega
      simp [evList, this]
  · simp [evList, h, bitsValue]

lemma sampleValue_off (d : RawData) (ω : ℕ → Bool) (h : sampleBits d = 0) (off : ℕ) :
    sampleValue d ω off = sampleValue d ω 0 := by
  unfold sampleBits at h
  rcases Nat.mul_eq_zero.mp h with h | h
  · have : n d = 0 := by rcases Nat.mul_eq_zero.mp h with h | h <;> exact h
    simp [sampleValue, this]
  · unfold sampleValue pairValue runChain
    simp only [evList_off d ω h _ 0]

lemma S_pos (d : RawData) : 0 < S d := by unfold S; omega

lemma batchA_eq (d : RawData) (B : ℕ) (coins : List Bool) (j : ℕ)
    (hS : 0 < sampleBits d → S d ≤ B) :
    batchA (prmOf d B, coins) j = batchAverage d (fun i => coins.getD i false) j := by
  have e1 : batchA (prmOf d B, coins) j = if sampleBits d = 0 then sampleA (prmOf d B, coins) 0
      else ((List.range (min (S d) B)).map (fun i =>
        sampleA (prmOf d B, coins) ((j * S d + i) * sampleBits d))).sum / ((min (S d) B : ℕ) : ℚ) :=
    rfl
  rw [e1]
  unfold batchAverage
  split_ifs with h
  · simp only [h, mul_zero, sampleA_eq, List.map_const', List.sum_replicate, nsmul_eq_mul,
      List.length_range]
    have : (S d : ℚ) ≠ 0 := by exact_mod_cast (S_pos d).ne'
    field_simp
  · rw [min_eq_left (hS (Nat.pos_of_ne_zero h))]
    simp only [sampleA_eq]

lemma medianA_eq (d : RawData) (B : ℕ) (coins : List Bool)
    (hS : 0 < sampleBits d → S d ≤ B) :
    medianA (prmOf d B, coins) = median d (fun i => coins.getD i false) := by
  have e1 : medianA (prmOf d B, coins) = (((List.range (r d)).map (batchA (prmOf d B, coins))).mergeSort
      (fun x y => decide (x ≤ y))).getD (r d / 2) 0 := rfl
  rw [e1, List.mergeSort_eq_insertionSort (fun x y : ℚ => x ≤ y)]
  unfold median
  rw [show batchA (prmOf d B, coins) = batchAverage d (fun i => coins.getD i false) from
    funext fun j => batchA_eq d B coins j hS]

lemma clip_eq (d : RawData) (B : ℕ) (h : d.1 ≤ B) : clip d B = d := by
  simp [clip, h]

theorem outA_eq (d : RawData) (B : ℕ) (coins : List Bool) (hn : d.1 ≤ B)
    (hS : 0 < sampleBits d → S d ≤ B) :
    outA (prm d B, coins) = output d (fun i => coins.getD i false) := by
  unfold outA output prm
  rw [clip_eq d B hn, medianA_eq d B coins hS]

end HypergraphUnreliability.FPRAS.DData.Alg

theorem solution (d : HypergraphUnreliability.FPRAS.Parse.RawData) (B : ℕ) (coins : List Bool)
    (hn : d.1 ≤ B)
    (hS : 0 < HypergraphUnreliability.FPRAS.DData.sampleBits d → HypergraphUnreliability.FPRAS.DData.S d ≤ B) :
    HypergraphUnreliability.FPRAS.DData.Alg.outA (HypergraphUnreliability.FPRAS.DData.Alg.prm d B, coins) =
      HypergraphUnreliability.FPRAS.DData.output d (fun i => coins.getD i false) :=
  HypergraphUnreliability.FPRAS.DData.Alg.outA_eq d B coins hn hS
