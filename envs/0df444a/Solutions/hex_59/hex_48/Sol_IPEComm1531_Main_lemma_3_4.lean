-- Prove2me | solution 1 for IPEComm1531.Main.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:04:59.30602+00:00
-- url     : https://prove2.me/submissions/41283562-cd15-4c6b-b376-99abf724cce0

import Mathlib
import Definitions.hex_7d.hex_a4.Def_IPEComm1531_Main_Addresses

open IPEComm1531.Main

namespace L34

lemma dist_comm {n : ℕ} (x y : Bits n) : distance x y = distance y x := by
  unfold distance; rw [add_comm]

lemma dist_self {n : ℕ} (x : Bits n) : distance x x = 0 := by
  unfold distance weight
  simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _; simp [CharTwo.add_self_eq_zero]

/-- bitsNat recursion. -/
lemma bitsNat_succ (n : ℕ) (x : Bits (n + 1)) :
    bitsNat x = (if x 0 = 0 then 0 else 2 ^ n) + bitsNat (Fin.tail x) := by
  unfold bitsNat
  rw [Fin.sum_univ_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.tail]
  congr 2
  rw [Fin.val_succ]; omega

lemma bitsNat_lt (n : ℕ) (x : Bits n) : bitsNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsNat]
  | succ n ih =>
    rw [bitsNat_succ]
    have := ih (Fin.tail x)
    split_ifs <;> rw [pow_succ] <;> omega

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma bitsNat_inj (n : ℕ) : Function.Injective (bitsNat (n := n)) := by
  induction n with
  | zero => intro x y _; funext i; exact i.elim0
  | succ n ih =>
    intro x y hxy
    rw [bitsNat_succ, bitsNat_succ] at hxy
    have h1 := bitsNat_lt n (Fin.tail x)
    have h2 := bitsNat_lt n (Fin.tail y)
    have h0 : x 0 = y 0 := by
      rcases zmod2_cases (x 0) with hx | hx <;> rcases zmod2_cases (y 0) with hy | hy <;>
        simp [hx, hy] at hxy ⊢ <;> omega
    have ht : Fin.tail x = Fin.tail y := by
      apply ih
      rw [h0] at hxy; omega
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, h0, ht]

lemma boolBit_inj : Function.Injective boolBit := by
  intro a b h; cases a <;> cases b <;> simp_all [boolBit]

lemma bitsOfNat_inj (n a b : ℕ) (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : bitsOfNat n a = bitsOfNat n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < n
  · have := congrFun h ⟨n - 1 - j, by omega⟩
    simp only [bitsOfNat] at this
    have e : n - 1 - (n - 1 - j) = j := by omega
    rw [e] at this
    exact boolBit_inj this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma bitsOfNat_surj (n : ℕ) (v : Bits n) : ∃ k < 2 ^ n, bitsOfNat n k = v := by
  have hcard : ((Finset.range (2 ^ n)).image (bitsOfNat n)).card = 2 ^ n := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact bitsOfNat_inj n a b ha hb hab
  have huniv : (Finset.range (2 ^ n)).image (bitsOfNat n) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hcard]; simp
  have : v ∈ (Finset.range (2 ^ n)).image (bitsOfNat n) := by rw [huniv]; exact Finset.mem_univ _
  simpa using this


def step (d : ℕ) (kept : List (Bits (8 * d))) (k : ℕ) : List (Bits (8 * d)) :=
  let v := bitsOfNat (8 * d) k
  if kept.length < 2 ^ d ∧ ∀ w ∈ kept, 2 * d ≤ distance w v then kept ++ [v] else kept

lemma addressStrings_eq (d : ℕ) : addressStrings d = (List.range (2 ^ (8 * d))).foldl (step d) [] := rfl

lemma fold_inv (d : ℕ) (hd : 1 ≤ d) (l : List ℕ) : ∀ kept : List (Bits (8 * d)),
    kept.Pairwise (fun w w' => 2 * d ≤ distance w w') → kept.length ≤ 2 ^ d →
    (l.foldl (step d) kept).Pairwise (fun w w' => 2 * d ≤ distance w w') ∧
    (l.foldl (step d) kept).length ≤ 2 ^ d ∧
    kept.length ≤ (l.foldl (step d) kept).length ∧
    (∀ w ∈ kept, w ∈ l.foldl (step d) kept) ∧
    ((l.foldl (step d) kept).length = 2 ^ d ∨
      ∀ k ∈ l, ∃ w ∈ l.foldl (step d) kept, distance w (bitsOfNat (8 * d) k) < 2 * d) := by
  induction l with
  | nil => intro kept h1 h2; simp [h1, h2]
  | cons k l ih =>
    intro kept h1 h2
    rw [List.foldl_cons]
    -- properties of step
    have hs1 : (step d kept k).Pairwise (fun w w' => 2 * d ≤ distance w w') := by
      unfold step; simp only
      split_ifs with hc
      · rw [List.pairwise_append]
        refine ⟨h1, by simp, ?_⟩
        intro a ha b hb
        simp at hb; subst hb; exact hc.2 a ha
      · exact h1
    have hs2 : (step d kept k).length ≤ 2 ^ d := by
      unfold step; simp only
      split_ifs with hc
      · simp; omega
      · exact h2
    have hs3 : kept.length ≤ (step d kept k).length := by
      unfold step; simp only
      split_ifs <;> simp
    have hs4 : ∀ w ∈ kept, w ∈ step d kept k := by
      unfold step; simp only
      split_ifs <;> simp_all
    obtain ⟨r1, r2, r3, r4, r5⟩ := ih (step d kept k) hs1 hs2
    refine ⟨r1, r2, le_trans hs3 r3, fun w hw => r4 w (hs4 w hw), ?_⟩
    by_cases hlen : (l.foldl (step d) (step d kept k)).length = 2 ^ d
    · exact Or.inl hlen
    · right
      have r5' := r5.resolve_left hlen
      intro k' hk'
      rcases List.mem_cons.mp hk' with rfl | hk'
      · by_cases hc : kept.length < 2 ^ d ∧ ∀ w ∈ kept, 2 * d ≤ distance w (bitsOfNat (8 * d) k')
        · have e : step d kept k' = kept ++ [bitsOfNat (8 * d) k'] := by unfold step; exact if_pos hc
          refine ⟨bitsOfNat (8 * d) k', r4 _ (by rw [e]; simp), ?_⟩
          rw [dist_self]; omega
        · have e : step d kept k' = kept := by unfold step; exact if_neg hc
          simp only [not_and_or, not_lt, not_forall, not_le] at hc
          rcases hc with hc | ⟨w, hw, hwd⟩
          · exfalso; apply hlen; omega
          · exact ⟨w, r4 w (hs4 w hw), hwd⟩
      · exact r5' k' hk'

lemma zmod2_sum (g : ZMod 2 → ℕ) : ∑ b, g b = g 0 + g 1 := by
  rfl

lemma sum_pow3 (n : ℕ) : ∑ u : Bits n, 3 ^ (n - weight u) = 4 ^ n := by
  have e : ∀ u : Bits n, 3 ^ (n - weight u) = ∏ i, (if u i = 0 then 3 else 1) := by
    intro u
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => u i = 0)
    unfold weight
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [ne_eq]
    omega
  simp_rw [e]
  have := (Finset.prod_univ_sum (fun (_ : Fin n) => (Finset.univ : Finset (ZMod 2)))
    (fun _ b => if b = 0 then 3 else 1)).symm
  rw [Fintype.piFinset_univ] at this
  rw [this]
  simp only [zmod2_sum]
  simp

lemma ball_bound (n m : ℕ) (w : Bits n) :
    (Finset.univ.filter fun v : Bits n => distance w v < m).card * 3 ^ (n - m) ≤ 4 ^ n := by
  rw [← sum_pow3 n]
  have hsh : ∑ v : Bits n, 3 ^ (n - weight (w + v)) = ∑ u : Bits n, 3 ^ (n - weight u) :=
    Equiv.sum_comp (Equiv.addLeft w) (fun u => 3 ^ (n - weight u))
  rw [← hsh, Finset.card_eq_sum_ones, Finset.sum_mul]
  calc ∑ v ∈ Finset.univ.filter (fun v : Bits n => distance w v < m), 1 * 3 ^ (n - m)
      ≤ ∑ v ∈ Finset.univ.filter (fun v : Bits n => distance w v < m), 3 ^ (n - weight (w + v)) := by
        apply Finset.sum_le_sum
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        unfold distance at hv
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ v : Bits n, 3 ^ (n - weight (w + v)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

lemma addr_props (d : ℕ) (hd : 1 ≤ d) :
    (addressStrings d).Pairwise (fun w w' => 2 * d ≤ distance w w') ∧
    (addressStrings d).length = 2 ^ d := by
  obtain ⟨r1, r2, -, -, r5⟩ := fold_inv d hd (List.range (2 ^ (8 * d))) [] (by simp) (by simp)
  rw [← addressStrings_eq] at r1 r2 r5
  refine ⟨r1, ?_⟩
  by_contra hne
  have hlt : (addressStrings d).length < 2 ^ d := lt_of_le_of_ne r2 hne
  have hcov := r5.resolve_left hne
  set res := addressStrings d
  have hsub : (Finset.univ : Finset (Bits (8 * d))) ⊆
      res.toFinset.biUnion (fun w => Finset.univ.filter fun v => distance w v < 2 * d) := by
    intro v _
    obtain ⟨k, hk, rfl⟩ := bitsOfNat_surj (8 * d) v
    obtain ⟨w, hw, hwd⟩ := hcov k (List.mem_range.mpr hk)
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w, hw, hwd⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardB : (Finset.univ : Finset (Bits (8 * d))).card = 2 ^ (8 * d) := by simp
  rw [hcardB] at h1
  have h2 : (∑ w ∈ res.toFinset, (Finset.univ.filter fun v => distance w v < 2 * d).card) *
      3 ^ (6 * d) ≤ res.toFinset.card * 4 ^ (8 * d) := by
    rw [Finset.sum_mul]
    calc _ ≤ ∑ w ∈ res.toFinset, 4 ^ (8 * d) := Finset.sum_le_sum (fun w _ => by
            have := ball_bound (8 * d) (2 * d) w
            rwa [show 8 * d - 2 * d = 6 * d by omega] at this)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have h3 : res.toFinset.card ≤ res.length := List.toFinset_card_le _
  have e1 : 2 ^ (8 * d) = 256 ^ d := by rw [pow_mul]; norm_num
  have e2 : 3 ^ (6 * d) = 729 ^ d := by rw [pow_mul]; norm_num
  have e3 : 4 ^ (8 * d) = 65536 ^ d := by rw [pow_mul]; norm_num
  have e4 : 2 ^ d * 65536 ^ d = 512 ^ d * 256 ^ d := by rw [← mul_pow, ← mul_pow]; norm_num
  have e5 : 512 ^ d ≤ 729 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have pos : 0 < 65536 ^ d := by positivity
  rw [e1] at h1
  rw [e2, e3] at h2
  have hA : 256 ^ d * 729 ^ d ≤ res.length * 65536 ^ d :=
    calc 256 ^ d * 729 ^ d ≤ (∑ w ∈ res.toFinset, (Finset.univ.filter fun v => distance w v < 2 * d).card) * 729 ^ d :=
          Nat.mul_le_mul_right _ h1
      _ ≤ res.toFinset.card * 65536 ^ d := h2
      _ ≤ res.length * 65536 ^ d := Nat.mul_le_mul_right _ h3
  have hB : res.length * 65536 ^ d < 2 ^ d * 65536 ^ d := Nat.mul_lt_mul_of_pos_right hlt pos
  have hC : 2 ^ d * 65536 ^ d ≤ 729 ^ d * 256 ^ d := by rw [e4]; exact Nat.mul_le_mul_right _ e5
  have := lt_of_le_of_lt hA (lt_of_lt_of_le hB hC)
  rw [mul_comm] at this
  exact lt_irrefl _ this


lemma addr_dist_ge (r d : ℕ) (hd : 1 ≤ d) (s s' : Bits d) :
    (r / (8 * d)) * distance ((addressStrings d)[bitsNat s]?.getD 0)
      ((addressStrings d)[bitsNat s']?.getD 0) ≤ distance (address r d s) (address r d s') := by
  set W := (addressStrings d)[bitsNat s]?.getD 0 with hW
  set W' := (addressStrings d)[bitsNat s']?.getD 0 with hW'
  set q := r / (8 * d) with hq
  have hm : 0 < 8 * d := by omega
  have hqm : q * (8 * d) ≤ r := Nat.div_mul_le_self r (8 * d)
  have hlt : ∀ p : Fin q × Fin (8 * d), p.1.val * (8 * d) + p.2.val < 8 * d * q := by
    intro p
    have h1 : (p.1.val + 1) * (8 * d) ≤ q * (8 * d) := Nat.mul_le_mul_right _ p.1.isLt
    have := p.2.isLt
    rw [add_mul, one_mul] at h1
    rw [mul_comm (8 * d) q]
    omega
  let φ : Fin q × Fin (8 * d) → Fin r := fun p => ⟨p.1.val * (8 * d) + p.2.val, by
    have := hlt p; rw [mul_comm (8 * d) q] at this; omega⟩
  have hmod : ∀ p : Fin q × Fin (8 * d), (p.1.val * (8 * d) + p.2.val) % (8 * d) = p.2.val := by
    intro p
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  have hdiv : ∀ p : Fin q × Fin (8 * d), (p.1.val * (8 * d) + p.2.val) / (8 * d) = p.1.val := by
    intro p
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.isLt, zero_add]
  have haddr : ∀ p : Fin q × Fin (8 * d), address r d s (φ p) = W p.2 ∧ address r d s' (φ p) = W' p.2 := by
    intro p
    have h := hlt p
    constructor
    · simp only [address, φ]
      rw [dif_pos (by rw [← hq]; exact h)]
      exact congrArg W (Fin.ext (hmod p))
    · simp only [address, φ]
      rw [dif_pos (by rw [← hq]; exact h)]
      exact congrArg W' (Fin.ext (hmod p))
  unfold distance weight
  have hcard : ((Finset.univ : Finset (Fin q)) ×ˢ
      (Finset.univ.filter fun k : Fin (8 * d) => (W + W') k ≠ 0)).card =
      q * (Finset.univ.filter fun k : Fin (8 * d) => (W + W') k ≠ 0).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_filter, Set.mem_prod, Set.mem_univ,
      Finset.mem_univ, true_and, Set.mem_setOf_eq, Pi.add_apply] at hp ⊢
    rw [(haddr p).1, (haddr p).2]; exact hp
  · intro p _ p' _ h
    have h' := congrArg Fin.val h
    simp only [φ] at h'
    have e1 := hmod p
    have e2 := hmod p'
    have e3 := hdiv p
    have e4 := hdiv p'
    rw [h'] at e1 e3
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

lemma logb_le (r : ℝ) (hr : 1 ≤ r) : Real.logb 2 r ≤ 3 * Real.sqrt r := by
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log r = 2 * Real.log (Real.sqrt r) := by
    have := Real.log_pow (Real.sqrt r) 2
    rw [Real.sq_sqrt (by linarith)] at this
    rw [this]; norm_num
  have h1 := Real.log_le_sub_one_of_pos hs
  have h2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl0 : 0 ≤ Real.log r := Real.log_nonneg hr
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end L34

open L34 in
theorem solution (C : ℝ) :
    ∃ N : ℕ, ∀ r d : ℕ, N ≤ r → (d : ℝ) ≤ C * Real.logb 2 r →
      ∀ σ σ' : Bits d, σ ≠ σ' →
        (r : ℝ) ≤ 5 * (distance (address r d σ) (address r d σ') : ℝ) := by
  set K := max C 0 with hK
  refine ⟨⌈(120 * K) ^ 2⌉₊ + 1, ?_⟩
  intro r d hr hd σ σ' hne
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hK0 : 0 ≤ K := le_max_right _ _
  have hCK : C ≤ K := le_max_left _ _
  have hrK : (120 * K) ^ 2 ≤ (r : ℝ) := by
    have := Nat.le_ceil ((120 * K) ^ 2)
    have h2 : ((⌈(120 * K) ^ 2⌉₊ : ℕ) : ℝ) ≤ r := by exact_mod_cast (show ⌈(120 * K) ^ 2⌉₊ ≤ r by omega)
    linarith
  have hsq : 120 * K ≤ Real.sqrt r := by
    rw [show 120 * K = Real.sqrt ((120 * K) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hrK
  have hlb := logb_le r hr1
  have hlb0 : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg (by norm_num) hr1
  have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have hd40 : 40 * (d : ℝ) ≤ r := by
    have : C * Real.logb 2 r ≤ K * (3 * Real.sqrt r) := by
      calc C * Real.logb 2 r ≤ K * Real.logb 2 r := mul_le_mul_of_nonneg_right hCK hlb0
        _ ≤ K * (3 * Real.sqrt r) := mul_le_mul_of_nonneg_left hlb hK0
    nlinarith
  have hd40n : 40 * d ≤ r := by exact_mod_cast hd40
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; exfalso; apply hne; funext i; exact i.elim0
    · exact h0
  obtain ⟨hpw, hlen⟩ := addr_props d hd1
  have hi := bitsNat_lt d σ
  have hi' := bitsNat_lt d σ'
  have hne' : bitsNat σ ≠ bitsNat σ' := fun h => hne (bitsNat_inj d h)
  have hW : 2 * d ≤ distance ((addressStrings d)[bitsNat σ]?.getD 0)
      ((addressStrings d)[bitsNat σ']?.getD 0) := by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.getD_some, Option.getD_some]
    rw [List.pairwise_iff_getElem] at hpw
    rcases lt_or_gt_of_ne hne' with h | h
    · exact hpw _ _ (by omega) (by omega) h
    · rw [dist_comm]; exact hpw _ _ (by omega) (by omega) h
  have hge := addr_dist_ge r d hd1 σ σ'
  have hdm : 8 * d * (r / (8 * d)) + r % (8 * d) = r := Nat.div_add_mod r (8 * d)
  have hmodlt : r % (8 * d) < 8 * d := Nat.mod_lt _ (by omega)
  have hmul : r / (8 * d) * (2 * d) ≤ r / (8 * d) * distance ((addressStrings d)[bitsNat σ]?.getD 0)
      ((addressStrings d)[bitsNat σ']?.getD 0) := Nat.mul_le_mul_left _ hW
  have e1 : 8 * d * (r / (8 * d)) = 8 * (d * (r / (8 * d))) := by ring
  have e2 : r / (8 * d) * (2 * d) = 2 * (d * (r / (8 * d))) := by ring
  have hfin : r ≤ 5 * distance (address r d σ) (address r d σ') := by omega
  exact_mod_cast hfin
