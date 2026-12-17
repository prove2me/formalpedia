-- Prove2me | solution 1 for MindUploadingTheory.noisy_random_access_storage_bound
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T07:13:15.879478+00:00
-- url     : https://prove2.me/submissions/86f73cd3-2e1c-42a7-9058-df18339b6ae4

import Definitions.hex_a9.hex_91.Def_MUT_FunctionalInformation
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Convex.Jensen
open scoped BigOperators
open MindUploadingTheory

namespace P2MFano

lemma gibbs {α : Type} [Fintype α] (P ν : α → ℝ) (hP : ∀ x, 0 ≤ P x) (hν : ∀ x, 0 ≤ ν x)
    (hν1 : ∑ x, ν x ≤ 1) (hpos : ∀ x, 0 < P x → 0 < ν x) (Q : ℝ) (hQ : Q = ∑ x, P x)
    (hQpos : 0 < Q) :
    ∑ x, P x * Real.log (ν x) ≤ ∑ x, P x * Real.log (P x / Q) := by
  have key : ∀ x, P x * Real.log (ν x) - P x * Real.log (P x / Q) ≤ Q * ν x - P x := by
    intro x
    rcases (hP x).eq_or_lt with h | h
    · rw [← h]; simp; nlinarith [hν x, hQpos]
    · have hνx := hpos x h
      have hlog : Real.log (ν x * Q / P x) ≤ ν x * Q / P x - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have e1 : Real.log (ν x * Q / P x) = Real.log (ν x) - Real.log (P x / Q) := by
        rw [Real.log_div (by positivity) h.ne', Real.log_mul hνx.ne' hQpos.ne',
          Real.log_div h.ne' hQpos.ne']
        ring
      rw [e1] at hlog
      have h2 : P x * (Real.log (ν x) - Real.log (P x / Q)) ≤ P x * (ν x * Q / P x - 1) :=
        mul_le_mul_of_nonneg_left hlog h.le
      have e : P x * (ν x * Q / P x - 1) = Q * ν x - P x := by field_simp
      nlinarith
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => key x)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hQ] at hs
  nlinarith

lemma sum_split {n : ℕ} (P : (Fin n → Bool) → ℝ) (i : Fin n) (g : Bool → ℝ) :
    ∑ x, P x * g (x i) =
      (∑ x with x i = true, P x) * g true + (∑ x with x i = false, P x) * g false := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = true)]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [hx.2]
  · have hf : (Finset.univ.filter fun x : Fin n → Bool => ¬ x i = true) =
        Finset.univ.filter fun x : Fin n → Bool => x i = false := by
      ext x; simp
    rw [hf, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_filter] at hx
    rw [hx.2]

lemma sum_split_total {n : ℕ} (P : (Fin n → Bool) → ℝ) (i : Fin n) :
    (∑ x with x i = true, P x) + (∑ x with x i = false, P x) = ∑ x, P x := by
  classical
  have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n → Bool => x i = true) P
  simpa using this


lemma per_z {n : ℕ} (P : (Fin n → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x) (Q : ℝ) (hQ : Q = ∑ x, P x) :
    -∑ i : Fin n, Q * Real.binEntropy ((∑ x with x i = true, P x) / Q) ≤
      ∑ x, P x * Real.log (P x / Q) := by
  classical
  rcases (show 0 ≤ Q by rw [hQ]; exact Finset.sum_nonneg (fun x _ => hP x)).eq_or_lt
    with h0 | hQpos
  · have hPz : ∀ x, P x = 0 := by
      intro x
      have : P x ≤ ∑ x, P x := Finset.single_le_sum (fun x _ => hP x) (Finset.mem_univ x)
      linarith [hP x]
    simp [hPz, ← h0]
  · set ρ : Fin n → ℝ := fun i => (∑ x with x i = true, P x) / Q with hρ
    have ha0 : ∀ i, 0 ≤ ∑ x with x i = true, P x := fun i => Finset.sum_nonneg (fun x _ => hP x)
    have hb0 : ∀ i, 0 ≤ ∑ x with x i = false, P x := fun i => Finset.sum_nonneg (fun x _ => hP x)
    have hρ0 : ∀ i, 0 ≤ ρ i := fun i => div_nonneg (ha0 i) hQpos.le
    have hρ1 : ∀ i, ρ i ≤ 1 := by
      intro i
      simp only [hρ]
      rw [div_le_one hQpos]
      have := sum_split_total P i
      linarith [hb0 i]
    have hρc : ∀ i, 1 - ρ i = (∑ x with x i = false, P x) / Q := by
      intro i
      simp only [hρ]
      have := sum_split_total P i
      field_simp
      linarith
    have hfac : ∀ x i, 0 < P x → 0 < (if x i then ρ i else 1 - ρ i) := by
      intro x i hx
      cases hxi : x i
      · simp only [Bool.false_eq_true, if_false]
        rw [hρc i]
        have hle : P x ≤ ∑ x' with x' i = false, P x' :=
          Finset.single_le_sum (f := P) (fun _ _ => hP _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi⟩)
        exact lt_of_lt_of_le (div_pos hx hQpos) (div_le_div_of_nonneg_right hle hQpos.le)
      · simp only [if_true]
        simp only [hρ]
        have hle : P x ≤ ∑ x' with x' i = true, P x' :=
          Finset.single_le_sum (f := P) (fun _ _ => hP _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxi⟩)
        exact lt_of_lt_of_le (div_pos hx hQpos) (div_le_div_of_nonneg_right hle hQpos.le)
    set ν : (Fin n → Bool) → ℝ := fun x => ∏ i, (if x i then ρ i else 1 - ρ i) with hν
    have hν0 : ∀ x, 0 ≤ ν x := by
      intro x
      apply Finset.prod_nonneg
      intro i _
      cases x i
      · simp [hρ1 i]
      · simp [hρ0 i]
    have hν1 : ∑ x, ν x ≤ 1 := by
      have h1 : ∑ x, ν x = ∏ i, ∑ b : Bool, (if b = true then ρ i else 1 - ρ i) :=
        (Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b = true then ρ i else 1 - ρ i)).symm
      rw [h1]
      apply le_of_eq
      apply Finset.prod_eq_one
      intro i _
      rw [Fintype.sum_bool]
      simp
    have hpos : ∀ x, 0 < P x → 0 < ν x := by
      intro x hx
      exact Finset.prod_pos (fun i _ => hfac x i hx)
    have hg := gibbs P ν hP hν0 hν1 hpos Q hQ hQpos
    have hlogν : ∀ x, P x * Real.log (ν x) =
        ∑ i, P x * Real.log (if x i then ρ i else 1 - ρ i) := by
      intro x
      rcases (hP x).eq_or_lt with h | h
      · simp [← h]
      · simp only [hν]
        rw [Real.log_prod (fun i _ => (hfac x i h).ne'), Finset.mul_sum]
    have hbit : ∀ i, ∑ x, P x * Real.log (if x i then ρ i else 1 - ρ i) =
        -(Q * Real.binEntropy (ρ i)) := by
      intro i
      rw [sum_split P i (fun b => Real.log (if b then ρ i else 1 - ρ i))]
      simp only [if_true, Bool.false_eq_true, if_false]
      have ha : ∑ x with x i = true, P x = Q * ρ i := by
        simp only [hρ]; field_simp
      have hb : ∑ x with x i = false, P x = Q * (1 - ρ i) := by
        rw [hρc i]; field_simp
      rw [ha, hb]
      simp only [Real.binEntropy, Real.log_inv]
      ring
    have hs : ∑ x, P x * Real.log (ν x) = -∑ i : Fin n, Q * Real.binEntropy (ρ i) := by
      simp_rw [hlogν]
      rw [Finset.sum_comm]
      simp_rw [hbit]
      rw [Finset.sum_neg_distrib]
    rw [hs] at hg
    exact hg


lemma ent_le_log_card {Z : Type} [Fintype Z] (Q : Z → ℝ) (hQ : ∀ z, 0 ≤ Q z)
    (h1 : ∑ z, Q z = 1) :
    -∑ z, Q z * Real.log (Q z) ≤ Real.log (Fintype.card Z) := by
  have hne : Nonempty Z := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  have hcpos : 0 < (Fintype.card Z : ℝ) := by exact_mod_cast Fintype.card_pos
  have key : ∀ z, Q z * (-Real.log (Q z) - Real.log (Fintype.card Z)) ≤ 1 / (Fintype.card Z) - Q z := by
    intro z
    rcases (hQ z).eq_or_lt with h | h
    · rw [← h]; simp
    · have hlog : Real.log (1 / ((Fintype.card Z) * Q z)) ≤ 1 / ((Fintype.card Z) * Q z) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have e1 : Real.log (1 / ((Fintype.card Z) * Q z)) =
          -Real.log (Q z) - Real.log (Fintype.card Z) := by
        rw [one_div, Real.log_inv, Real.log_mul hcpos.ne' h.ne']; ring
      rw [e1] at hlog
      have h2 := mul_le_mul_of_nonneg_left hlog h.le
      have e : Q z * (1 / ((Fintype.card Z) * Q z) - 1) = 1 / (Fintype.card Z) - Q z := by
        field_simp
      linarith
  have hs := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => key z)
  have e2 : (Fintype.card Z : ℝ) * (1 / (Fintype.card Z)) = 1 := by field_simp
  have e3 : ∑ z, Q z * (-Real.log (Q z) - Real.log (Fintype.card Z)) =
      -∑ z, Q z * Real.log (Q z) - Real.log (Fintype.card Z) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
    rw [← Finset.sum_mul, h1]; ring
  have e4 : ∑ z : Z, (1 / (Fintype.card Z : ℝ) - Q z) = 0 := by
    rw [Finset.sum_sub_distrib, h1]
    simp [e2]
  rw [e3, e4] at hs
  linarith


lemma jensen_part {κ : Type} [Fintype κ] (w ρ : κ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∑ k, w k = 1) (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : ∀ k, ρ k ≤ 1)
    (e : ℝ) (he0 : 0 ≤ e) (he : e < 1/2)
    (hmin : ∑ k, w k * min (ρ k) (1 - ρ k) ≤ e) :
    ∑ k, w k * Real.binEntropy (ρ k) ≤ Real.binEntropy e := by
  set m : κ → ℝ := fun k => min (ρ k) (1 - ρ k) with hm
  have hm0 : ∀ k, 0 ≤ m k := fun k => le_min (hρ0 k) (by linarith [hρ1 k])
  have hmhalf : ∀ k, m k ≤ 1/2 := by
    intro k
    by_contra h
    push_neg at h
    have h1 : m k ≤ ρ k := min_le_left _ _
    have h2 : m k ≤ 1 - ρ k := min_le_right _ _
    linarith
  have hent : ∀ k, Real.binEntropy (ρ k) = Real.binEntropy (m k) := by
    intro k
    rcases le_total (ρ k) (1 - ρ k) with h | h
    · simp only [hm, min_eq_left h]
    · simp only [hm, min_eq_right h, Real.binEntropy_one_sub]
  have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := Finset.univ) (w := w)
    (p := m) (fun k _ => hw k) hw1 (fun k _ => ⟨hm0 k, by linarith [hmhalf k]⟩)
  simp only [smul_eq_mul] at hJ
  simp_rw [hent]
  refine hJ.trans ?_
  have hmono := Real.binEntropy_strictMonoOn.monotoneOn
  have hs0 : 0 ≤ ∑ k, w k * m k := Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (hm0 k))
  have hsle : ∑ k, w k * m k ≤ e := hmin
  apply hmono
  · exact ⟨hs0, by linarith⟩
  · exact ⟨he0, by linarith⟩
  · exact hsle

end P2MFano

open P2MFano

theorem solution
    (n b : ℕ) (hn : 0 < n) {Z : Type} [Fintype Z]
    (E : (Fin n → Bool) → Z → ℝ) (D : Z → Fin n → ℝ)
    (hE : ∀ x, IsFiniteLaw (E x)) (hD : ∀ z i, 0 ≤ D z i ∧ D z i ≤ 1)
    (hcapacity : Fintype.card Z ≤ 2^b)
    (e : ℝ) (he : 0 ≤ e ∧ e < 1/2)
    (herr : randomAccessError E D ≤ e) :
    (n:ℝ) * (1 - binaryEntropy e / Real.log 2) ≤ (b:ℝ) := by
  classical
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  set N : ℝ := (2:ℝ)^n with hN
  have hNpos : 0 < N := by positivity
  have hlogN : Real.log N = n * Real.log 2 := by simp [hN, Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hEnn : ∀ x z, 0 ≤ E x z := fun x z => (hE x).1 z
  have hE1 : ∀ x z, E x z ≤ 1 := by
    intro x z
    have := Finset.single_le_sum (f := E x) (fun z _ => hEnn x z) (Finset.mem_univ z)
    rw [(hE x).2] at this
    exact this
  set P : Z → (Fin n → Bool) → ℝ := fun z x => E x z / N with hP
  have hP0 : ∀ z x, 0 ≤ P z x := fun z x => div_nonneg (hEnn x z) hNpos.le
  set Q : Z → ℝ := fun z => ∑ x, P z x with hQ
  have hQ0 : ∀ z, 0 ≤ Q z := fun z => Finset.sum_nonneg (fun x _ => hP0 z x)
  have hcardX : (Fintype.card (Fin n → Bool) : ℝ) = N := by simp [hN]
  have hQsum : ∑ z, Q z = 1 := by
    simp only [hQ, hP]
    rw [Finset.sum_comm]
    have : ∀ x : Fin n → Bool, ∑ z, E x z / N = 1 / N := by
      intro x
      rw [← Finset.sum_div, (hE x).2]
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX]
    field_simp
  -- Part A: upper bound
  have hA1 : ∀ z x, P z x * Real.log (P z x / Q z) ≤ P z x * (-(n * Real.log 2) - Real.log (Q z)) := by
    intro z x
    rcases (hP0 z x).eq_or_lt with h | h
    · rw [← h]; simp
    · have hQpos : 0 < Q z := lt_of_lt_of_le h
        (Finset.single_le_sum (f := P z) (fun x _ => hP0 z x) (Finset.mem_univ x))
      have hEpos : 0 < E x z := by
        have : 0 < E x z / N := h
        exact (div_pos_iff_of_pos_right hNpos).mp this
      have hlogP : Real.log (P z x) = Real.log (E x z) - n * Real.log 2 := by
        simp only [hP]
        rw [Real.log_div hEpos.ne' hNpos.ne', hlogN]
      have hlogE : Real.log (E x z) ≤ 0 := Real.log_nonpos hEpos.le (hE1 x z)
      have : Real.log (P z x / Q z) ≤ -(n * Real.log 2) - Real.log (Q z) := by
        rw [Real.log_div h.ne' hQpos.ne', hlogP]
        linarith
      exact mul_le_mul_of_nonneg_left this h.le
  have hSA : ∑ z, ∑ x, P z x * Real.log (P z x / Q z) ≤ (b - n) * Real.log 2 := by
    have h1 : ∑ z, ∑ x, P z x * Real.log (P z x / Q z) ≤
        ∑ z, ∑ x, P z x * (-(n * Real.log 2) - Real.log (Q z)) :=
      Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun x _ => hA1 z x))
    have h2 : ∑ z, ∑ x, P z x * (-(n * Real.log 2) - Real.log (Q z)) =
        -(n * Real.log 2) - ∑ z, Q z * Real.log (Q z) := by
      have : ∀ z, ∑ x, P z x * (-(n * Real.log 2) - Real.log (Q z)) =
          Q z * (-(n * Real.log 2)) - Q z * Real.log (Q z) := by
        intro z
        rw [← Finset.sum_mul]
        ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hQsum]
      ring
    have h3 := ent_le_log_card Q hQ0 hQsum
    have hcpos : 0 < Fintype.card Z := by
      by_contra h
      have : Fintype.card Z = 0 := by omega
      rw [Fintype.card_eq_zero_iff] at this
      have := hQsum
      simp at this
    have h4 : Real.log (Fintype.card Z) ≤ b * Real.log 2 := by
      have : Real.log (Fintype.card Z) ≤ Real.log ((2:ℝ)^b) :=
        Real.log_le_log (by exact_mod_cast hcpos) (by exact_mod_cast hcapacity)
      rwa [Real.log_pow] at this
    nlinarith
  -- Part B
  set a : Fin n → Z → ℝ := fun i z => ∑ x with x i = true, P z x with ha
  have ha0 : ∀ i z, 0 ≤ a i z := fun i z => Finset.sum_nonneg (fun x _ => hP0 z x)
  have hb0 : ∀ i z, 0 ≤ ∑ x with x i = false, P z x :=
    fun i z => Finset.sum_nonneg (fun x _ => hP0 z x)
  have hbQ : ∀ i z, ∑ x with x i = false, P z x = Q z - a i z := by
    intro i z
    have := sum_split_total (P z) i
    simp only [ha, hQ]
    linarith
  have haQ : ∀ i z, a i z ≤ Q z := by
    intro i z
    have := hb0 i z
    rw [hbQ] at this
    linarith
  have hB : ∀ z, -∑ i : Fin n, Q z * Real.binEntropy (a i z / Q z) ≤
      ∑ x, P z x * Real.log (P z x / Q z) := fun z => per_z (P z) (hP0 z) (Q z) rfl
  -- error formula
  set ε : Fin n → Z → ℝ := fun i z => a i z * (1 - D z i) + (Q z - a i z) * D z i with hε
  have hsplit : ∀ i z, ∑ x, P z x * (if x i = true then 1 - D z i else D z i) = ε i z := by
    intro i z
    rw [sum_split (P z) i (fun bb => if bb = true then 1 - D z i else D z i), hbQ]
    simp [hε, ha]
  have herr' : randomAccessError E D = (1 / n) * ∑ z, ∑ i, ε i z := by
    unfold randomAccessError
    have h2 : ∀ x z, E x z * ∑ i : Fin n, (if x i then 1 - D z i else D z i) =
        N * ∑ i : Fin n, P z x * (if x i = true then 1 - D z i else D z i) := by
      intro x z
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hP]
      field_simp
    have h1 : ∑ x : Fin n → Bool, ∑ z, E x z * ∑ i : Fin n, (if x i then 1 - D z i else D z i) =
        N * ∑ z, ∑ i, ε i z := by
      calc ∑ x : Fin n → Bool, ∑ z, E x z * ∑ i : Fin n, (if x i then 1 - D z i else D z i)
          = ∑ x : Fin n → Bool, ∑ z, N * ∑ i : Fin n,
              P z x * (if x i = true then 1 - D z i else D z i) :=
            Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => h2 x z))
        _ = ∑ z, ∑ x : Fin n → Bool, N * ∑ i : Fin n,
              P z x * (if x i = true then 1 - D z i else D z i) := Finset.sum_comm
        _ = ∑ z, N * ∑ i, ε i z := by
            apply Finset.sum_congr rfl
            intro z _
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            exact hsplit i z
        _ = N * ∑ z, ∑ i, ε i z := by rw [Finset.mul_sum]
    rw [h1]
    field_simp
    rw [hN]
    ring
  -- Part C
  have hQρ : ∀ i z, Q z * (a i z / Q z) = a i z := by
    intro i z
    rcases (hQ0 z).eq_or_lt with h | h
    · have : a i z = 0 := le_antisymm (by have := haQ i z; linarith) (ha0 i z)
      rw [this, ← h]; simp
    · field_simp
  have hρ0 : ∀ i z, 0 ≤ a i z / Q z := fun i z => div_nonneg (ha0 i z) (hQ0 z)
  have hρ1 : ∀ i z, a i z / Q z ≤ 1 := by
    intro i z
    rcases (hQ0 z).eq_or_lt with h | h
    · have : a i z = 0 := le_antisymm (by have := haQ i z; linarith) (ha0 i z)
      rw [this]; simp
    · rw [div_le_one h]; exact haQ i z
  have hmin_term : ∀ i z, Q z * min (a i z / Q z) (1 - a i z / Q z) ≤ ε i z := by
    intro i z
    have hMa : Q z * min (a i z / Q z) (1 - a i z / Q z) ≤ a i z := by
      calc Q z * min (a i z / Q z) (1 - a i z / Q z) ≤ Q z * (a i z / Q z) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (hQ0 z)
        _ = a i z := hQρ i z
    have hMb : Q z * min (a i z / Q z) (1 - a i z / Q z) ≤ Q z - a i z := by
      calc Q z * min (a i z / Q z) (1 - a i z / Q z) ≤ Q z * (1 - a i z / Q z) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (hQ0 z)
        _ = Q z - a i z := by rw [mul_sub, mul_one, hQρ i z]
    have hD0 := (hD z i).1
    have hD1 := (hD z i).2
    simp only [hε]
    nlinarith [mul_le_mul_of_nonneg_right hMa (sub_nonneg.mpr hD1),
      mul_le_mul_of_nonneg_right hMb hD0]
  have hC : ∑ z, ∑ i, Q z * Real.binEntropy (a i z / Q z) ≤ n * Real.binEntropy e := by
    have hJ := jensen_part (κ := Z × Fin n) (fun p => Q p.1 / n) (fun p => a p.2 p.1 / Q p.1)
      (fun p => div_nonneg (hQ0 p.1) hnR.le) ?_ (fun p => hρ0 p.2 p.1) (fun p => hρ1 p.2 p.1)
      e he.1 he.2 ?_
    · rw [Fintype.sum_prod_type] at hJ
      have h3 : ∑ z, ∑ i, Q z / n * Real.binEntropy (a i z / Q z) =
          (1 / n) * ∑ z, ∑ i, Q z * Real.binEntropy (a i z / Q z) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        field_simp
      rw [h3] at hJ
      have := mul_le_mul_of_nonneg_left hJ hnR.le
      calc ∑ z, ∑ i, Q z * Real.binEntropy (a i z / Q z)
          = n * ((1 / n) * ∑ z, ∑ i, Q z * Real.binEntropy (a i z / Q z)) := by field_simp
        _ ≤ n * Real.binEntropy e := this
    · rw [Fintype.sum_prod_type]
      have : ∀ z, ∑ i : Fin n, Q z / n = Q z := by
        intro z
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      simp_rw [this]
      exact hQsum
    · rw [Fintype.sum_prod_type]
      have h4 : ∑ z, ∑ i, Q z / n * min (a i z / Q z) (1 - a i z / Q z) ≤
          (1 / n) * ∑ z, ∑ i, ε i z := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro z _
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro i _
        have := hmin_term i z
        have h5 : Q z / n * min (a i z / Q z) (1 - a i z / Q z) =
            (1 / n) * (Q z * min (a i z / Q z) (1 - a i z / Q z)) := by field_simp
        rw [h5]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      rw [← herr'] at h4
      exact h4.trans herr
  -- combine
  have hSB : -(∑ z, ∑ i, Q z * Real.binEntropy (a i z / Q z)) ≤
      ∑ z, ∑ x, P z x * Real.log (P z x / Q z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun z _ => hB z)
  have hbe : binaryEntropy e = Real.binEntropy e := by
    unfold binaryEntropy Real.binEntropy
    simp only [Real.log_inv]
    ring
  rw [hbe]
  have hfin : (n:ℝ) * Real.log 2 - n * Real.binEntropy e ≤ b * Real.log 2 := by nlinarith
  have e5 : (n:ℝ) * (1 - Real.binEntropy e / Real.log 2) =
      (n * Real.log 2 - n * Real.binEntropy e) / Real.log 2 := by field_simp
  rw [e5, div_le_iff₀ hlog2]
  exact hfin
