-- Prove2me | solution 1 for QAdviceGoodCodes.lemma_6_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:19:26.79426+00:00
-- url     : https://prove2.me/submissions/65373c4d-9566-4577-8a72-4357b95d10e1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3a.hex_3d.Def_QAdviceGoodCodes_Oracle
import Theorems.hex_9d.hex_90.Thm_QAdviceGoodCodes_corollary_4_18

set_option autoImplicit false

open QAdviceGoodCodes

/-- Expanding a sum over curried Boolean functions of a product of per-entry factors. -/
lemma l66_prod_formula {ι Sg : Type} [Fintype ι] [DecidableEq ι] [Fintype Sg] [DecidableEq Sg]
    (f : ι → Sg → Bool → ℝ) :
    ∑ G : ι → Sg → Bool, ∏ i, ∏ a, f i a (G i a) = ∏ i, ∏ a, ∑ c, f i a c := by
  calc ∑ G : ι → Sg → Bool, ∏ i, ∏ a, f i a (G i a)
      = ∏ i, ∑ g : Sg → Bool, ∏ a, f i a (g a) :=
        (Fintype.prod_sum (fun (i : ι) (g : Sg → Bool) => ∏ a, f i a (g a))).symm
    _ = ∏ i, ∏ a, ∑ c, f i a c := by
        apply Finset.prod_congr rfl
        intro i _
        exact (Fintype.prod_sum (fun (a : Sg) (c : Bool) => f i a c)).symm

open Classical in
/-- Probability of a cylinder event under `Bias_{n,p,Σ}`: prescribing the values of `G` on the
sets `S i ⊆ Σ` (row `i`) has probability at most `(1 − p)^{∑_i |S i|}` when `0 ≤ p ≤ 1/2`. -/
lemma l66_cylinder {ι Sg : Type} [Fintype ι] [DecidableEq ι] [Fintype Sg] [DecidableEq Sg]
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) (S : ι → Finset Sg) (b : ι → Sg → Bool) :
    ∑ G : ι → Sg → Bool, biasN p G * (if ∀ i, ∀ a ∈ S i, G i a = b i a then (1 : ℝ) else 0) ≤
      (1 - p) ^ (∑ i, (S i).card) := by
  -- the indicator is a product of per-entry indicators
  have hind : ∀ G : ι → Sg → Bool,
      (if ∀ i, ∀ a ∈ S i, G i a = b i a then (1 : ℝ) else 0) =
        ∏ i, ∏ a, (if a ∈ S i then (if G i a = b i a then (1 : ℝ) else 0) else 1) := by
    intro G
    by_cases hG : ∀ i, ∀ a ∈ S i, G i a = b i a
    · rw [if_pos hG]
      symm
      apply Finset.prod_eq_one
      intro i _
      apply Finset.prod_eq_one
      intro a _
      by_cases ha : a ∈ S i
      · rw [if_pos ha, if_pos (hG i a ha)]
      · rw [if_neg ha]
    · rw [if_neg hG]
      push Not at hG
      obtain ⟨i, a, ha, hne⟩ := hG
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      rw [if_pos ha, if_neg hne]
  have hprod : ∀ G : ι → Sg → Bool,
      biasN p G * (if ∀ i, ∀ a ∈ S i, G i a = b i a then (1 : ℝ) else 0) =
        ∏ i, ∏ a, ((if G i a then p else 1 - p) *
          (if a ∈ S i then (if G i a = b i a then (1 : ℝ) else 0) else 1)) := by
    intro G
    rw [hind G]
    unfold biasN biasW
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun G _ => hprod G)]
  rw [l66_prod_formula (fun i a c => (if c then p else 1 - p) *
          (if a ∈ S i then (if c = b i a then (1 : ℝ) else 0) else 1))]
  -- each factor is at most `1 − p` on `S i` and equal to `1` off it
  have hfac : ∀ i a, ∑ c : Bool, ((if c then p else 1 - p) *
          (if a ∈ S i then (if c = b i a then (1 : ℝ) else 0) else 1)) ≤
        (if a ∈ S i then 1 - p else 1) := by
    intro i a
    rw [Fintype.sum_bool]
    by_cases ha : a ∈ S i
    · simp only [ha, if_true]
      cases hb : b i a <;> simp <;> linarith
    · simp [ha] <;> linarith
  have hfac0 : ∀ i a, 0 ≤ ∑ c : Bool, ((if c then p else 1 - p) *
          (if a ∈ S i then (if c = b i a then (1 : ℝ) else 0) else 1)) := by
    intro i a
    rw [Fintype.sum_bool]
    by_cases ha : a ∈ S i
    · simp only [ha, if_true]
      cases hb : b i a <;> simp <;> linarith
    · simp [ha] <;> linarith
  calc ∏ i, ∏ a, ∑ c : Bool, ((if c then p else 1 - p) *
          (if a ∈ S i then (if c = b i a then (1 : ℝ) else 0) else 1))
      ≤ ∏ i, ∏ a, (if a ∈ S i then 1 - p else 1) := by
        apply Finset.prod_le_prod
        · intro i _
          exact Finset.prod_nonneg (fun a _ => hfac0 i a)
        · intro i _
          apply Finset.prod_le_prod
          · intro a _
            exact hfac0 i a
          · intro a _
            exact hfac i a
    _ = ∏ i, (1 - p) ^ (S i).card := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ = (1 - p) ^ (∑ i, (S i).card) := by
        rw [Finset.prod_pow_eq_pow_sum]

/-- The weights of `Bias_{n,p,Σ}` are nonnegative for `0 ≤ p ≤ 1`. -/
lemma l66_biasN_nonneg {ι Sg : Type} [Fintype ι] [Fintype Sg] (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (G : ι → Sg → Bool) : 0 ≤ biasN p G := by
  unfold biasN biasW
  apply Finset.prod_nonneg
  intro i _
  apply Finset.prod_nonneg
  intro a _
  split_ifs <;> linarith

open Classical in
/-- For a fixed tuple `T`, the probability over `H` that `T` is a list of `ℓ` distinct points of
`R_{C,H}` is at most `(1 − 1/λ^4)^{λ^5 ℓ/2}` (proof of Lemma 6.6). -/
lemma l66_tuple_bound (lam0 : ℕ)
    (h18 : ∀ lam : ℕ, lam0 ≤ lam → ∀ (q : ℕ) [Fact q.Prime], lam ^ 5 < q → q ≤ 2 * lam ^ 5 →
      ∀ ℓ : ℝ, ℓ ≤ (2 : ℝ) ^ lam → IsListRecoverable (multCodeQ q lam) ℓ (2 * ℓ))
    (lam : ℕ) (hlam0 : lam0 ≤ lam) (hlam2 : 2 ≤ lam) (q : ℕ) [Fact q.Prime]
    (hq1 : lam ^ 5 < q) (hq2 : q ≤ 2 * lam ^ 5) (ℓ : ℕ) (hℓ : (ℓ : ℝ) ≤ (2 : ℝ) ^ lam)
    (T : Fin ℓ → XQ q lam) :
    ∑ H : HashQ q lam, biasN ((1 : ℝ) / (lam : ℝ) ^ 4) H *
        (if ValidTupleQ q lam H T then (1 : ℝ) else 0) ≤
      (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) := by
  set p : ℝ := (1 : ℝ) / (lam : ℝ) ^ 4 with hp_def
  have hlamR : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam2
  have hl4 : (16 : ℝ) ≤ (lam : ℝ) ^ 4 := by
    have h2 : (2 : ℝ) ^ 4 ≤ (lam : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hlamR 4
    norm_num at h2
    linarith
  have hp0 : 0 ≤ p := by positivity
  have hp_half : p ≤ 1 / 2 := by
    rw [hp_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp1 : 0 < 1 - p := by linarith
  have hp1' : 1 - p ≤ 1 := by linarith
  have hlq : lam < q := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) lam) hq1
  by_cases hex : ∃ H0, ValidTupleQ q lam H0 T
  swap
  · push Not at hex
    have hz : ∀ H : HashQ q lam, biasN p H * (if ValidTupleQ q lam H T then (1 : ℝ) else 0) = 0 := by
      intro H
      rw [if_neg (hex H), mul_zero]
    rw [Finset.sum_congr rfl (fun H _ => hz H), Finset.sum_const_zero]
    exact Real.rpow_nonneg hp1.le _
  obtain ⟨H0, hT0inj, hT0⟩ := hex
  let V : Fin ℓ → Word (Fin q) lam (ZMod q) := fun k => (T k).2
  have hVC : ∀ k, V k ∈ multCodeQ q lam := fun k => (hT0 k).1
  have hVinj : Function.Injective V := by
    intro k k' h
    apply hT0inj
    apply Prod.ext _ h
    funext m
    have e1 := (hT0 k).2 ⟨m, lt_trans m.isLt hlq⟩
    have e2 := (hT0 k').2 ⟨m, lt_trans m.isLt hlq⟩
    have hV : (T k).2 = (T k').2 := h
    rw [hV] at e1
    rw [e1] at e2
    simpa [pad] using e2
  let S : Fin q → Finset (Fin lam → ZMod q) := fun j => Finset.univ.image (fun k => V k j)
  -- counting the constrained entries, via list recoverability (Corollary 4.18)
  have hcount : (lam : ℝ) ^ 5 * (ℓ : ℝ) / 2 ≤ (((∑ j, (S j).card : ℕ)) : ℝ) := by
    set N : ℕ := ∑ j, (S j).card with hN
    have hge : (ℓ : ℝ) ≤
        (({c | c ∈ multCodeQ q lam ∧ ∀ j, c j ∈ S j} : Set (Word (Fin q) lam (ZMod q))).ncard : ℝ) := by
      have hsub : Set.range V ⊆ {c | c ∈ multCodeQ q lam ∧ ∀ j, c j ∈ S j} := by
        rintro c ⟨k, rfl⟩
        exact ⟨hVC k, fun j => Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_range_of_injective hVinj, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    have hq5 : (lam : ℝ) ^ 5 ≤ q := by exact_mod_cast hq1.le
    have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
    by_cases hA : (N : ℝ) / q ≤ (2 : ℝ) ^ lam
    · have hLR := h18 lam hlam0 q hq1 hq2 ((N : ℝ) / q) hA
      unfold IsListRecoverable at hLR
      have h2 := hLR S (by rw [Fintype.card_fin, hN, Nat.cast_sum])
      have h3 : (ℓ : ℝ) ≤ 2 * ((N : ℝ) / q) := le_trans hge h2
      have h4 : (ℓ : ℝ) * q ≤ 2 * N := by
        have := mul_le_mul_of_nonneg_right h3 hq_pos.le
        rwa [show 2 * ((N : ℝ) / q) * q = 2 * N by field_simp] at this
      nlinarith [mul_le_mul_of_nonneg_left hq5 hℓ0]
    · push Not at hA
      have h4 : (ℓ : ℝ) * q < N := by
        have := (lt_div_iff₀ hq_pos).1 (lt_of_le_of_lt hℓ hA)
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hq5 hℓ0]
  -- the values of `H` forced by validity
  let b : Fin q → (Fin lam → ZMod q) → Bool := fun j σ =>
    if h : ∃ k, V k j = σ then pad (T (Classical.choose h)).1 j else false
  have hsub : ∀ H : HashQ q lam, ValidTupleQ q lam H T → ∀ j, ∀ σ ∈ S j, H j σ = b j σ := by
    intro H hH j σ hσ
    have hex' : ∃ k, V k j = σ := by
      simpa [S] using hσ
    simp only [b, dif_pos hex']
    have hk := Classical.choose_spec hex'
    have h1 : H j (V (Classical.choose hex') j) = pad (T (Classical.choose hex')).1 j :=
      (hH.2 (Classical.choose hex')).2 j
    calc H j σ = H j (V (Classical.choose hex') j) := by rw [hk]
      _ = _ := h1
  have hmono : ∑ H : HashQ q lam, biasN p H * (if ValidTupleQ q lam H T then (1 : ℝ) else 0) ≤
      ∑ H : HashQ q lam, biasN p H * (if ∀ j, ∀ σ ∈ S j, H j σ = b j σ then (1 : ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro H _
    apply mul_le_mul_of_nonneg_left _ (l66_biasN_nonneg p hp0 (by linarith) H)
    by_cases hv : ValidTupleQ q lam H T
    · rw [if_pos hv, if_pos (hsub H hv)]
    · rw [if_neg hv]
      split_ifs <;> norm_num
  have hcyl := l66_cylinder p hp0 hp_half S b
  calc ∑ H : HashQ q lam, biasN p H * (if ValidTupleQ q lam H T then (1 : ℝ) else 0)
      ≤ ∑ H : HashQ q lam, biasN p H * (if ∀ j, ∀ σ ∈ S j, H j σ = b j σ then (1 : ℝ) else 0) := hmono
    _ ≤ (1 - p) ^ (∑ j, (S j).card) := by convert hcyl
    _ = (1 - p) ^ (((∑ j, (S j).card : ℕ)) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (1 - p) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hp1 hp1' hcount

theorem solution :
    ∃ lam0 : ℕ, ∀ lam : ℕ, lam0 ≤ lam → ∀ (q : ℕ) [Fact q.Prime], lam ^ 5 < q → q ≤ 2 * lam ^ 5 →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (2 : ℝ) ^ lam → ∀ D : (Fin ℓ → XQ q lam) → ℝ, IsSubDist D →
        hashExp q lam (guessSuccQ q lam D) ≤
          (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) := by
  obtain ⟨lam0, h18⟩ := QAdviceGoodCodes.corollary_4_18
  refine ⟨max lam0 2, fun lam hlam q _ hq1 hq2 ℓ hℓ D hD => ?_⟩
  have hlam0 : lam0 ≤ lam := le_trans (le_max_left _ _) hlam
  have hlam2 : 2 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlamR : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam2
  have hl4 : (16 : ℝ) ≤ (lam : ℝ) ^ 4 := by
    have h2 : (2 : ℝ) ^ 4 ≤ (lam : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hlamR 4
    norm_num at h2
    linarith
  have hbase : 0 ≤ 1 - 1 / (lam : ℝ) ^ 4 := by
    have : 1 / (lam : ℝ) ^ 4 ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith
  have hβ0 : 0 ≤ (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) :=
    Real.rpow_nonneg hbase _
  classical
  unfold hashExp biasExp guessSuccQ
  have hswap : ∀ H : HashQ q lam, biasN ((1 : ℝ) / (lam : ℝ) ^ 4) H *
        (∑ T, if ValidTupleQ q lam H T then D T else 0) =
      ∑ T, D T * (biasN ((1 : ℝ) / (lam : ℝ) ^ 4) H *
        (if ValidTupleQ q lam H T then (1 : ℝ) else 0)) := by
    intro H
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun H _ => hswap H), Finset.sum_comm]
  calc ∑ T, ∑ H : HashQ q lam, D T * (biasN ((1 : ℝ) / (lam : ℝ) ^ 4) H *
          (if ValidTupleQ q lam H T then (1 : ℝ) else 0))
      = ∑ T, D T * ∑ H : HashQ q lam, biasN ((1 : ℝ) / (lam : ℝ) ^ 4) H *
          (if ValidTupleQ q lam H T then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro T _
        rw [Finset.mul_sum]
    _ ≤ ∑ T, D T * (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) := by
        apply Finset.sum_le_sum
        intro T _
        apply mul_le_mul_of_nonneg_left _ (hD.1 T)
        convert l66_tuple_bound lam0 h18 lam hlam0 hlam2 q hq1 hq2 ℓ hℓ T
    _ = (∑ T, D T) * (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) := by
        rw [Finset.sum_mul]
    _ ≤ 1 * (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hD.2 hβ0
    _ = (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) := one_mul _
