-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.filter_survival
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:44.528945+00:00
-- url     : https://prove2.me/submissions/4c1e94bf-5c06-424e-96f0-372f5213b669

import Theorems.hex_f7.hex_bd.Thm_SubsetSumPartialMatch_SubsetSum_affine_hash_survival
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction

open Finset SubsetSumPartialMatch.SubsetSum

/-- `hashProb` as a normalized indicator sum, for any decidability instance. -/
theorem hashProb_sum (p : ℕ) (hp : 0 < p) (E : ℕ → ℕ → Prop) [∀ a b, Decidable (E a b)] :
    hashProb p E * (p : ℝ) ^ 2 =
      ∑ ω ∈ range p ×ˢ range p, (if E ω.1 ω.2 then (1 : ℝ) else 0) := by
  unfold hashProb
  rw [div_mul_cancel₀ _ (by positivity), Finset.natCast_card_filter]
  apply sum_congr rfl; intro ω _
  by_cases h : E ω.1 ω.2 <;> simp [h]

theorem hashProb_nonneg (p : ℕ) (E : ℕ → ℕ → Prop) : 0 ≤ hashProb p E := by
  unfold hashProb; positivity

/-- Second moment bound on a finite uniform space. -/
theorem second_moment (Ω : Finset (ℕ × ℕ)) (P Q : ℝ) (CK : Finset ℤ)
    (Sv : ℤ → ℕ × ℕ → Prop) [∀ k ω, Decidable (Sv k ω)]
    (h1 : ∀ k ∈ CK, ∑ ω ∈ Ω, (if Sv k ω then (1:ℝ) else 0) = P * Q)
    (h2 : ∀ k ∈ CK, ∀ k' ∈ CK, k ≠ k' →
      ∑ ω ∈ Ω, (if Sv k ω ∧ Sv k' ω then (1:ℝ) else 0) = Q * Q)
    (hm : 0 < CK.card) (hQ : 0 < Q) :
    (CK.card : ℝ) * P ^ 2 * Q ≤
      (∑ ω ∈ Ω, (if ∃ k ∈ CK, Sv k ω then (1:ℝ) else 0)) * (P + ((CK.card : ℝ) - 1) * Q) := by
  classical
  set m : ℝ := (CK.card : ℝ) with hmdef
  set X : ℕ × ℕ → ℝ := fun ω => ∑ k ∈ CK, (if Sv k ω then (1:ℝ) else 0) with hX
  set e : ℕ × ℕ → ℝ := fun ω => if ∃ k ∈ CK, Sv k ω then (1:ℝ) else 0 with he
  have hsumX : ∑ ω ∈ Ω, X ω = m * (P * Q) := by
    simp only [hX]; rw [sum_comm, sum_congr rfl h1, sum_const, nsmul_eq_mul]
  have hsumX2 : ∑ ω ∈ Ω, X ω ^ 2 = m * (P * Q + (m - 1) * (Q * Q)) := by
    have : ∀ ω ∈ Ω, X ω ^ 2 = ∑ k ∈ CK, ∑ k' ∈ CK,
        (if Sv k ω ∧ Sv k' ω then (1:ℝ) else 0) := by
      intro ω _
      simp only [hX, sq, sum_mul_sum]
      apply sum_congr rfl; intro k _; apply sum_congr rfl; intro k' _
      by_cases a : Sv k ω <;> by_cases b : Sv k' ω <;> simp [a, b]
    rw [sum_congr rfl this, sum_comm]
    have inner : ∀ k ∈ CK, ∑ k' ∈ CK, ∑ ω ∈ Ω,
        (if Sv k ω ∧ Sv k' ω then (1:ℝ) else 0) = P * Q + (m - 1) * (Q * Q) := by
      intro k hk
      rw [← add_sum_erase CK _ hk]
      have hself : ∑ ω ∈ Ω, (if Sv k ω ∧ Sv k ω then (1:ℝ) else 0) = P * Q := by
        rw [← h1 k hk]; apply sum_congr rfl; intro ω _; simp
      rw [hself, sum_congr rfl (fun k' hk' => h2 k hk k' (mem_of_mem_erase hk')
        (ne_of_mem_erase hk').symm), sum_const, card_erase_of_mem hk, nsmul_eq_mul]
      rw [hmdef, Nat.cast_sub (by omega)]; push_cast; ring
    simp_rw [sum_comm (s := Ω) (t := CK)]
    rw [sum_congr rfl inner, sum_const, nsmul_eq_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Ω e X
  have heX : ∀ ω ∈ Ω, e ω * X ω = X ω := by
    intro ω _
    simp only [he]
    split_ifs with h
    · ring
    · simp only [hX, zero_mul]
      symm; apply sum_eq_zero; intro k hk
      have : ¬ Sv k ω := fun hs => h ⟨k, hk, hs⟩
      simp [this]
  have he2 : ∀ ω ∈ Ω, e ω ^ 2 = e ω := by
    intro ω _; simp only [he]; split_ifs <;> simp
  rw [sum_congr rfl heX, sum_congr rfl he2, hsumX, hsumX2] at hcs
  have hm' : (0:ℝ) < m := by rw [hmdef]; exact_mod_cast hm
  have hE : 0 ≤ ∑ ω ∈ Ω, e ω := sum_nonneg (fun ω _ => by simp only [he]; split_ifs <;> norm_num)
  -- (m P Q)^2 ≤ E * m (P Q + (m-1) Q^2); divide by m Q
  have key : m * Q * (m * P ^ 2 * Q) ≤ m * Q * ((∑ ω ∈ Ω, e ω) * (P + (m - 1) * Q)) := by
    nlinarith [hcs]
  exact le_of_mul_le_mul_left key (by positivity)

theorem nsum_pos {n : ℕ} (z : Fin n → ℤ) : 0 < Nsum z := by
  unfold Nsum prefixSums
  apply card_pos.mpr
  exact ⟨0, mem_image.mpr ⟨∅, empty_mem_powerset _, by simp⟩⟩

theorem leftKey_bound {n ℓ : ℕ} (z : Fin n → ℤ) (a : Fin n → ℤ) (ha : a ∈ leftList n ℓ) :
    |leftKey z a| ≤ ∑ i, |z i| := by
  unfold leftKey dot
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hai : a i = 0 ∨ a i = 1 := by
    have := (Fintype.mem_piFinset.mp ha) i
    split_ifs at this <;> simp_all
  rcases hai with h | h <;> simp [h]

theorem solution {l r ξ : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) (hξ : 0 < ξ)
    (hlr : l + r ≤ 1 / 2 - 2 * ξ) {n : ℕ} (hn : 6 ∣ n) (hpos : 0 < n)
    (z : Fin n → ℤ) (τ : ℤ) :
    (∀ w ≤ n / 6,
      (∀ a ∈ leftList n (splitPoint n l r (density n w)),
        hashProb (hashModulus z τ)
          (fun α β => Survives (hashModulus z τ) (hashWindow z τ) α β (leftKey z a)) <
            2 / (Nsum z : ℝ)) ∧
      (∀ b ∈ rightList n (splitPoint n l r (density n w)) w,
        hashProb (hashModulus z τ)
          (fun α β => Survives (hashModulus z τ) (hashWindow z τ) α β (rightKey z τ b)) <
            2 / (Nsum z : ℝ))) ∧
    (∀ c : Fin n → Bool, IsSolution z τ c → ∀ w ≤ n / 6,
      (Nsum z : ℝ) / ((n : ℝ) / 3 + 2) ≤
          ((correctKeys z c (splitPoint n l r (density n w)) w).card : ℝ) →
        1 / ((n : ℝ) / 3 + 3) ≤
          hashProb (hashModulus z τ) (fun α β =>
            ∃ k ∈ correctKeys z c (splitPoint n l r (density n w)) w,
              Survives (hashModulus z τ) (hashWindow z τ) α β k)) := by
  classical
  set N := Nsum z with hNdef
  have hN : 0 < N := nsum_pos z
  set S : ℕ := τ.natAbs + ∑ i, (z i).natAbs + 1 with hSdef
  set U := Nat.log 2 (2 * N * S) + 1 with hUdef
  set L := Nat.log 2 N with hLdef
  have hLU : L ≤ U := by
    have : L ≤ Nat.log 2 (2 * N * S) := Nat.log_mono_right (by
      have : 1 ≤ S := by omega
      nlinarith)
    omega
  have hp : hashModulus z τ = 2 ^ U := rfl
  have hq : hashWindow z τ = 2 ^ (U - L) := by
    show hashModulus z τ / 2 ^ Nat.log 2 (Nsum z) = _
    rw [hp]; exact Nat.pow_div hLU (by norm_num)
  have hpL : 2 ^ L ≤ N := Nat.pow_log_le_self 2 hN.ne'
  have hNL : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  obtain ⟨hA1, hA2⟩ := affine_hash_survival U (U - L) (Nat.sub_le U L)
  have hprob : ∀ k : ℤ, hashProb (2 ^ U) (fun α β => Survives (2 ^ U) (2 ^ (U - L)) α β k) =
      1 / (2 : ℝ) ^ L := by
    intro k; rw [hA1 k]
    have : (2:ℝ) ^ U = 2 ^ (U - L) * 2 ^ L := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  have hsmall : 1 / (2 : ℝ) ^ L < 2 / (N : ℝ) := by
    have hN' : (0:ℝ) < N := by exact_mod_cast hN
    rw [div_lt_div_iff₀ (by positivity) hN']
    have : (N : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hNL
    rw [pow_succ] at this; linarith
  refine ⟨fun w _ => ⟨fun a _ => ?_, fun b _ => ?_⟩, ?_⟩
  · rw [hp, hq, hprob]; exact hsmall
  · rw [hp, hq, hprob]; exact hsmall
  intro c _ w _ hcard
  set CK := correctKeys z c (splitPoint n l r (density n w)) w with hCK
  rw [hp, hq]
  -- q > 2 S
  have hq2S : 2 * S < 2 ^ (U - L) := by
    have h1 : 2 * N * S < 2 ^ U := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : 2 ^ U = 2 ^ (U - L) * 2 ^ L := by rw [← pow_add]; congr 1; omega
    rw [h2] at h1
    have h3 : 2 * S * 2 ^ L ≤ 2 * N * S := by
      calc 2 * S * 2 ^ L = 2 * 2 ^ L * S := by ring
        _ ≤ 2 * N * S := by gcongr
    exact Nat.lt_of_mul_lt_mul_right (h3.trans_lt h1)
  have hkey : ∀ k ∈ CK, |k| ≤ ∑ i, |z i| := by
    intro k hk
    rw [hCK] at hk; unfold correctKeys at hk
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hk
    exact leftKey_bound z a (mem_filter.mp ha).1
  have hsumS : ∑ i, |z i| < (S : ℤ) := by
    rw [hSdef]; push_cast
    have : ∑ i, |z i| = ∑ i, ((z i).natAbs : ℤ) := sum_congr rfl (fun i _ => by simp)
    rw [this]; have := abs_nonneg τ; simp
  have hdiff : ∀ k ∈ CK, ∀ k' ∈ CK, |k - k'| < (2:ℤ) ^ (U - L) := by
    intro k hk k' hk'
    have := abs_sub k k'
    have e : ((2 ^ (U - L) : ℕ) : ℤ) = (2:ℤ) ^ (U - L) := by push_cast; rfl
    have h2 : (2 * S : ℤ) < (2:ℤ) ^ (U - L) := by rw [← e]; exact_mod_cast hq2S
    linarith [hkey k hk, hkey k' hk']
  -- probabilities to sums
  have hP0 : (0:ℕ) < 2 ^ U := by positivity
  set P : ℝ := (2:ℝ) ^ U with hPdef
  set Q : ℝ := (2:ℝ) ^ (U - L) with hQdef
  have hPQ : P = Q * 2 ^ L := by rw [hPdef, hQdef, ← pow_add]; congr 1; omega
  have hcast : ((2 ^ U : ℕ) : ℝ) = P := by push_cast; rfl
  have h1 : ∀ k ∈ CK, ∑ ω ∈ range (2 ^ U) ×ˢ range (2 ^ U),
      (if Survives (2 ^ U) (2 ^ (U - L)) ω.1 ω.2 k then (1:ℝ) else 0) = P * Q := by
    intro k _
    have hh := hashProb_sum _ hP0 (fun α β => Survives (2 ^ U) (2 ^ (U - L)) α β k)
    beta_reduce at hh
    rw [← hh, hA1 k, hcast]
    rw [hPdef, hQdef]; field_simp
  have h2 : ∀ k ∈ CK, ∀ k' ∈ CK, k ≠ k' → ∑ ω ∈ range (2 ^ U) ×ˢ range (2 ^ U),
      (if Survives (2 ^ U) (2 ^ (U - L)) ω.1 ω.2 k ∧
        Survives (2 ^ U) (2 ^ (U - L)) ω.1 ω.2 k' then (1:ℝ) else 0) = Q * Q := by
    intro k hk k' hk' hne
    have hh := hashProb_sum _ hP0 (fun α β => Survives (2 ^ U) (2 ^ (U - L)) α β k ∧
        Survives (2 ^ U) (2 ^ (U - L)) α β k')
    beta_reduce at hh
    rw [← hh, hA2 k k' (abs_pos.mpr (sub_ne_zero.mpr hne)) (hdiff k hk k' hk'), hA1, hA1, hcast]
    rw [hPdef, hQdef]; field_simp
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hc : (0:ℝ) < (n:ℝ) / 3 + 2 := by positivity
  have hm : 0 < CK.card := by
    have : (0:ℝ) < CK.card := lt_of_lt_of_le (div_pos hNr hc) hcard
    exact_mod_cast this
  have hQ : (0:ℝ) < Q := by positivity
  have hsm := second_moment (range (2 ^ U) ×ˢ range (2 ^ U)) P Q CK
    (fun k ω => Survives (2 ^ U) (2 ^ (U - L)) ω.1 ω.2 k) h1 h2 hm hQ
  have hEsum := hashProb_sum (2 ^ U) hP0 (fun α β =>
    ∃ k ∈ CK, Survives (2 ^ U) (2 ^ (U - L)) α β k)
  rw [hcast] at hEsum
  beta_reduce at hEsum hsm
  rw [← hEsum] at hsm
  set H := hashProb (2 ^ U) (fun α β => ∃ k ∈ CK, Survives (2 ^ U) (2 ^ (U - L)) α β k)
  set m : ℝ := (CK.card : ℝ)
  set c : ℝ := (n:ℝ) / 3 + 2
  have hm1 : (1:ℝ) ≤ m := by
    have h1' : 1 ≤ CK.card := hm
    have : (1:ℝ) ≤ (CK.card : ℝ) := by exact_mod_cast h1'
    exact this
  -- m q c ≥ N q ≥ p
  have hmc : (N : ℝ) ≤ m * c := by
    have := (div_le_iff₀ hc).mp hcard; linarith
  have hNP : P ≤ N * Q := by
    rw [hPQ]; have : ((2:ℝ) ^ L) ≤ N := by exact_mod_cast hpL
    rw [mul_comm Q]; exact mul_le_mul_of_nonneg_right this hQ.le
  have hP : 0 < P := by positivity
  have key : P ≤ m * c * Q :=
    calc P ≤ N * Q := hNP
      _ ≤ m * c * Q := mul_le_mul_of_nonneg_right hmc hQ.le
  -- hsm : m * P^2 * Q ≤ H * P^2 * (P + (m - 1) * Q)
  have hden : 0 < P + (m - 1) * Q := by
    have := mul_nonneg (sub_nonneg.mpr hm1) hQ.le; linarith
  rw [show (n:ℝ) / 3 + 3 = c + 1 by simp only [c]; ring]
  rw [div_le_iff₀ (by positivity)]
  -- 1 ≤ H (c+1): from m P^2 Q ≤ H P^2 (P + (m-1)Q) and P + (m-1)Q ≤ (c+1) m Q
  have hb : P + (m - 1) * Q ≤ (c + 1) * (m * Q) := by
    have e1 : (c + 1) * (m * Q) = m * c * Q + m * Q := by ring
    have e2 : (m - 1) * Q = m * Q - Q := by ring
    rw [e1, e2]; linarith
  have hH : 0 ≤ H := hashProb_nonneg _ _
  have : m * P ^ 2 * Q ≤ H * P ^ 2 * ((c + 1) * (m * Q)) := by
    calc m * P ^ 2 * Q ≤ H * P ^ 2 * (P + (m - 1) * Q) := hsm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (mul_nonneg hH (sq_nonneg P))
  have hm0 : 0 < m := by linarith
  have hpos2 : 0 < m * P ^ 2 * Q := mul_pos (mul_pos hm0 (pow_pos hP 2)) hQ
  have h3 : m * P ^ 2 * Q * 1 ≤ m * P ^ 2 * Q * (H * (c + 1)) := by
    calc m * P ^ 2 * Q * 1 = m * P ^ 2 * Q := by ring
      _ ≤ H * P ^ 2 * ((c + 1) * (m * Q)) := this
      _ = m * P ^ 2 * Q * (H * (c + 1)) := by ring
  exact le_of_mul_le_mul_left h3 hpos2
