-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P65.binomial_spinEmbeddings
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:43:20.621943+00:00
-- url     : https://prove2.me/submissions/efefdd87-6cc5-4458-acca-9a2eb17786c7

import Definitions.hex_df.hex_9b.Def_QAlgorithms_Papers_Independent_Intakenext100_P65

open QAlgorithms.Papers.Independent.Intakenext100.P65
open scoped ComplexConjugate Matrix

noncomputable section

private def coordinateEmbedding {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e : ι → α) (v : ι → ℂ) (a : α) : ℂ :=
  ∑ i, if a = e i then v i else 0

private theorem coordinateEmbedding_apply {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e : ι → α) (he : Function.Injective e) (v : ι → ℂ) (i : ι) :
    coordinateEmbedding e v (e i) = v i := by
  classical
  simp [coordinateEmbedding, he.eq_iff, eq_comm (a := i)]

private theorem coordinateEmbedding_zero {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e : ι → α) (v : ι → ℂ) {a : α} (ha : a ∉ Set.range e) :
    coordinateEmbedding e v a = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact if_neg (fun h => ha ⟨i, h.symm⟩)

private theorem coordinateEmbedding_inner {ι α : Type*} [Fintype ι] [DecidableEq α]
    (e : ι → α) (he : Function.Injective e) (v w : ι → ℂ) :
    (∑' a, conj (coordinateEmbedding e v a) * coordinateEmbedding e w a) =
      ∑ i, conj (v i) * w i := by
  let f : ι ↪ α := ⟨e, he⟩
  rw [tsum_eq_sum (s := Finset.univ.map f)]
  · rw [Finset.sum_map]
    simp only [show ∀ i, f i = e i from fun _ => rfl, coordinateEmbedding_apply e he]
  · intro a ha
    have h : a ∉ Set.range e := fun ⟨i, hi⟩ =>
      ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [coordinateEmbedding_zero e w h, mul_zero]

private def spaced (S : ℕ) {M : ℕ} (m : Fin (M + 1)) : ℕ := (S + 1) * m.val

private theorem spaced_injective (S M : ℕ) :
    Function.Injective (spaced S : Fin (M + 1) → ℕ) := by
  intro i j h
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos S) h

private theorem embedOne_antipodal (N S : ℕ) (mu : Fin 2) :
    embedOne (N + 1) S (antipodal (N + 1) mu) = binomialCodeCoordinates N S mu := by
  funext n
  change coordinateEmbedding (spaced S) _ n = _
  unfold binomialCodeCoordinates
  split_ifs with h
  · let i : Fin (N + 2) := ⟨n / (S + 1), by omega⟩
    have hi : spaced S i = n := by
      simpa [spaced, i, h.1] using Nat.div_add_mod n (S + 1)
    calc
      _ = coordinateEmbedding (spaced S) (antipodal (N + 1) mu) (spaced S i) := by rw [hi]
      _ = _ := coordinateEmbedding_apply (spaced S) (spaced_injective S (N + 1)) _ i
  · apply coordinateEmbedding_zero
    rintro ⟨i, hi⟩
    apply h
    rw [← hi]
    constructor
    · simp [spaced]
    · simpa [spaced, Nat.mul_div_cancel_left _ (Nat.succ_pos S)] using Nat.le_of_lt_succ i.isLt

private theorem edge_weight_left (M k : ℕ) :
    Real.sqrt ((k + 1 : ℝ) * ((M : ℝ) - k)) * Real.sqrt (M.choose k : ℝ) =
      (k + 1 : ℝ) * Real.sqrt (M.choose (k + 1) : ℝ) := by
  by_cases hk : k ≤ M
  · have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) - k := Nat.cast_sub hk
    have h : ((M.choose (k + 1) : ℕ) : ℝ) * (k + 1) =
        (M.choose k : ℝ) * ((M : ℝ) - k) := by
      rw [← hcast]
      exact_mod_cast Nat.choose_succ_right_eq M k
    rw [← Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ M.choose k)]
    rw [show (k + 1 : ℝ) * ((M : ℝ) - k) * (M.choose k : ℝ) =
        (k + 1) ^ 2 * (M.choose (k + 1) : ℝ) by rw [pow_two]; linear_combination -(k + 1 : ℝ) * h]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : M < k),
      Nat.choose_eq_zero_of_lt (by omega : M < k + 1)]
    simp

private theorem edge_weight_right (M k : ℕ) (hk : k ≤ M) :
    Real.sqrt ((k + 1 : ℝ) * ((M : ℝ) - k)) * Real.sqrt (M.choose (k + 1) : ℝ) =
      ((M : ℝ) - k) * Real.sqrt (M.choose k : ℝ) := by
  have hcast : ((M - k : ℕ) : ℝ) = (M : ℝ) - k := Nat.cast_sub hk
  have hd : 0 ≤ (M : ℝ) - k := hcast ▸ Nat.cast_nonneg _
  have h : ((M.choose (k + 1) : ℕ) : ℝ) * (k + 1) =
      (M.choose k : ℝ) * ((M : ℝ) - k) := by
    rw [← hcast]
    exact_mod_cast Nat.choose_succ_right_eq M k
  rw [← Real.sqrt_mul' _ (by positivity : (0 : ℝ) ≤ M.choose (k + 1))]
  rw [show (k + 1 : ℝ) * ((M : ℝ) - k) * (M.choose (k + 1) : ℝ) =
      ((M : ℝ) - k) ^ 2 * (M.choose k : ℝ) by rw [pow_two]; linear_combination ((M : ℝ) - k) * h]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]

private theorem sign_step (a k : ℕ) : (-1 : ℂ) ^ (a * (k + 1)) =
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ (a * k) := by
  rw [Nat.mul_succ, pow_add, mul_comm]

private theorem sign_step_reverse (a k : ℕ) : (-1 : ℂ) ^ (a * k) =
    (-1 : ℂ) ^ a * (-1 : ℂ) ^ (a * (k + 1)) := by
  rw [sign_step, ← mul_assoc, ← mul_pow]
  simp

private theorem spin_entry_left (M : ℕ) (mu : Fin 2) (i j : Fin (M + 1))
    (h : i.val = j.val + 1) :
    spinX M i j * antipodal M mu j =
      (-1 : ℂ) ^ mu.val * (i.val : ℂ) / 2 * antipodal M mu i := by
  unfold spinX
  rw [if_pos h]
  simp only [antipodal, h, Nat.cast_add, Nat.cast_one]
  rw [sign_step_reverse mu.val j.val]
  have hw := congrArg Complex.ofReal (edge_weight_left M j.val)
  push_cast at hw ⊢
  linear_combination (((-1 : ℂ) ^ mu.val * (-1 : ℂ) ^ (mu.val * (j.val + 1))) /
    (Real.sqrt ((2 : ℝ) ^ M) : ℂ) / 2) * hw

private theorem spin_entry_right (M : ℕ) (mu : Fin 2) (i j : Fin (M + 1))
    (h : j.val = i.val + 1) :
    spinX M i j * antipodal M mu j =
      (-1 : ℂ) ^ mu.val * ((M : ℂ) - i.val) / 2 * antipodal M mu i := by
  have h' : i.val ≠ j.val + 1 := by omega
  unfold spinX
  rw [if_neg h', if_pos h]
  simp only [antipodal, h, Nat.cast_add, Nat.cast_one]
  rw [sign_step mu.val i.val]
  have hw := congrArg Complex.ofReal (edge_weight_right M i.val (Nat.le_of_lt_succ i.isLt))
  push_cast at hw ⊢
  linear_combination (((-1 : ℂ) ^ mu.val * (-1 : ℂ) ^ (mu.val * i.val)) /
    (Real.sqrt ((2 : ℝ) ^ M) : ℂ) / 2) * hw

private theorem antipodal_eigen (M : ℕ) (mu : Fin 2) :
    (spinX M).mulVec (antipodal M mu) =
      ((-1 : ℂ) ^ mu.val * (M : ℂ) / 2) • antipodal M mu := by
  funext i
  change (∑ j, spinX M i j * antipodal M mu j) = _
  let left := (-1 : ℂ) ^ mu.val * (i.val : ℂ) / 2 * antipodal M mu i
  let right := (-1 : ℂ) ^ mu.val * ((M : ℂ) - i.val) / 2 * antipodal M mu i
  calc
    _ = ∑ j : Fin (M + 1), ((if i.val = j.val + 1 then left else 0) +
          (if j.val = i.val + 1 then right else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i.val = j.val + 1
        · have h' : j.val ≠ i.val + 1 := by omega
          simpa only [if_pos h, if_neg h', add_zero, left] using spin_entry_left M mu i j h
        · by_cases h' : j.val = i.val + 1
          · simpa only [if_neg h, if_pos h', zero_add, right] using spin_entry_right M mu i j h'
          · simp [spinX, h, h']
    _ = left + right := by
      rw [Finset.sum_add_distrib]
      congr 1
      · by_cases hi : i.val = 0
        · simp [left, hi]
        · let j : Fin (M + 1) := ⟨i.val - 1, by omega⟩
          have hj : i.val = j.val + 1 := by dsimp [j]; omega
          simp only [show ∀ k : Fin (M + 1), i.val = k.val + 1 ↔ k = j from by
            intro k
            constructor
            · intro hk; apply Fin.ext; omega
            · rintro rfl; exact hj, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · by_cases hi : i.val < M
        · let j : Fin (M + 1) := ⟨i.val + 1, by omega⟩
          simp only [show ∀ k : Fin (M + 1), k.val = i.val + 1 ↔ k = j from
            fun k => (Fin.ext_iff (a := k) (b := j)).symm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        · have hiM : i.val = M := by omega
          simp [right, hiM]
    _ = _ := by
      simp only [left, right, Pi.smul_apply, smul_eq_mul]
      ring

open QAlgorithms (hammingWeight)

private def wordSupport {K : ℕ} (x : Fin K → Fin 2) : Finset (Fin K) :=
  Finset.univ.filter fun i => (x i).val = 1

private theorem wordSupport_injective (K : ℕ) :
    Function.Injective (wordSupport : (Fin K → Fin 2) → Finset (Fin K)) := by
  intro x y h
  funext i
  have hi : (x i).val = 1 ↔ (y i).val = 1 := by
    simpa [wordSupport] using congrArg (fun s : Finset (Fin K) => i ∈ s) h
  apply Fin.ext
  have hx := (x i).isLt
  have hy := (y i).isLt
  omega

private theorem wordSupport_card (K r : ℕ) :
    (Finset.univ.filter (fun x : Fin K → Fin 2 => (wordSupport x).card = r)).card = K.choose r := by
  classical
  calc
    _ = (Finset.powersetCard r (Finset.univ : Finset (Fin K))).card := by
      refine Finset.card_bij (fun x _ => wordSupport x) ?_ ?_ ?_
      · intro x hx
        simpa [Finset.mem_powersetCard] using (Finset.mem_filter.mp hx).2
      · intro x _ y _ h
        exact wordSupport_injective K h
      · intro s hs
        let x (i : Fin K) : Fin 2 := if i ∈ s then 1 else 0
        have hx : wordSupport x = s := by
          ext i
          by_cases hi : i ∈ s <;> simp [wordSupport, x, hi]
        exact ⟨x, by simp [hx, (Finset.mem_powersetCard.mp hs).2], hx⟩
    _ = _ := by simp [Finset.card_powersetCard]

private theorem dicke_coordinate (K r : ℕ) (x : Fin K → Fin 2) :
    qubitDickeCoordinates K r x =
      if (wordSupport x).card = r then (Real.sqrt (K.choose r : ℝ) : ℂ)⁻¹ else 0 := by
  simp [qubitDickeCoordinates, QAlgorithms.Papers.Independent.Information100.P22.dicke,
    hammingWeight, wordSupport]
  split_ifs with h <;> simp [h]

private theorem dicke_inner (K r s : ℕ) (hr : r ≤ K) :
    (∑ x : Fin K → Fin 2, conj (qubitDickeCoordinates K r x) * qubitDickeCoordinates K s x) =
      if r = s then 1 else 0 := by
  classical
  by_cases hrs : r = s
  · subst s
    rw [if_pos rfl]
    have hchoose : (K.choose r : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
    have hsqrt : (Real.sqrt (K.choose r : ℝ) : ℂ) * (Real.sqrt (K.choose r : ℝ) : ℂ) =
        (K.choose r : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      norm_cast
    calc
      _ = ∑ x : Fin K → Fin 2, if (wordSupport x).card = r then (K.choose r : ℂ)⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [dicke_coordinate]
        split_ifs <;> simp [← mul_inv, hsqrt]
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, wordSupport_card, nsmul_eq_mul,
                      mul_inv_cancel₀ hchoose]
  · rw [if_neg hrs]
    apply Finset.sum_eq_zero
    intro x _
    simp only [dicke_coordinate]
    split_ifs with h₁ h₂ <;> simp_all

private theorem embedDicke_inner (M S K : ℕ) (hK : (S + 1) * M ≤ K)
    (v w : Fin (M + 1) → ℂ) :
    (∑ x : Fin K → Fin 2, conj (embedDicke M S K v x) * embedDicke M S K w x) =
      ∑ i, conj (v i) * w i := by
  classical
  have hspace (i : Fin (M + 1)) : spaced S i ≤ K :=
    (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)).trans hK
  let d (i : Fin (M + 1)) := qubitDickeCoordinates K (spaced S i)
  change (∑ x : Fin K → Fin 2, conj (∑ i, v i * d i x) * (∑ j, w j * d j x)) = _
  simp only [map_sum, map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  have h (j : Fin (M + 1)) :
      (∑ x : Fin K → Fin 2, conj (v i) * conj (d i x) * (w j * d j x)) =
        if j = i then conj (v i) * w i else 0 := by
    calc
      _ = (conj (v i) * w j) * ∑ x : Fin K → Fin 2, conj (d i x) * d j x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [dicke_inner K _ _ (hspace i)]
        by_cases hij : j = i
        · subst j
          simp
        · simp [(spaced_injective S M).eq_iff, hij, Ne.symm hij]
  simp_rw [h]
  simp

theorem solution (N S K : ℕ) (hK : (S + 1) * (N + 1) ≤ K) :
    (∀ mu : Fin 2, (spinX (N + 1)).mulVec (antipodal (N + 1) mu) =
      ((-1 : ℂ) ^ mu.val * ((N + 1 : ℕ) : ℂ) / 2) • antipodal (N + 1) mu ∧
      embedOne (N + 1) S (antipodal (N + 1) mu) = binomialCodeCoordinates N S mu) ∧
    (∀ v w : Fin (N + 2) → ℂ,
      fockInner (embedOne (N + 1) S v) (embedOne (N + 1) S w) = ∑ m, conj (v m) * w m) ∧
    (∀ v w : Fin (N + 2) → ℂ,
      (∑' n : ℕ × ℕ, conj (embedTwo (N + 1) S v n) * embedTwo (N + 1) S w n) =
        ∑ m, conj (v m) * w m) ∧
    (∀ v w : Fin (N + 2) → ℂ,
      (∑ x : Fin K → Fin 2, conj (embedDicke (N + 1) S K v x) * embedDicke (N + 1) S K w x) =
        ∑ m, conj (v m) * w m) := by
  refine ⟨fun mu => ⟨antipodal_eigen (N + 1) mu, embedOne_antipodal N S mu⟩, ?_, ?_,
    embedDicke_inner (N + 1) S K hK⟩
  · intro v w
    exact coordinateEmbedding_inner (spaced S) (spaced_injective S (N + 1)) v w
  · intro v w
    let e (m : Fin (N + 2)) := ((S + 1) * (N + 1 - m.val), spaced S m)
    exact coordinateEmbedding_inner e
      (fun _ _ h => spaced_injective S (N + 1) (congrArg Prod.snd h)) v w
