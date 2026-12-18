-- Prove2me | solution 1 for NotMicrocrypt.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:29:51.522605+00:00
-- url     : https://prove2.me/submissions/b9415ede-368c-4d1d-92f0-87f9a5b64d51

import Mathlib
import Definitions.hex_6c.hex_4b.Def_NotMicrocrypt_Dist

open scoped BigOperators Matrix ComplexOrder

open NotMicrocrypt

namespace L53aux

lemma firstArgmax_spec {J : Type} [Fintype J] [LinearOrder J] [Nonempty J] (f : J → ℝ) (j' : J) :
    f j' ≤ f (firstArgmax f) := by
  classical
  unfold firstArgmax
  generalize_proofs hne
  have h := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at h
  exact h.2 j'

variable {Ω : Type} [Fintype Ω]

lemma dist_le_one (P : Ω → ℝ) (hP : IsDist P) (ω : Ω) : P ω ≤ 1 := by
  have := Finset.single_le_sum (fun x _ => hP.1 x) (Finset.mem_univ ω)
  rw [hP.2] at this
  exact this

/-- Products of numbers in `[0, 1]` are `s η`-close when the factors are `η`-close. -/
lemma prod_diff {s : ℕ} (a b : Fin s → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (η : ℝ) (hab : ∀ i, |a i - b i| ≤ η) :
    |∏ i, a i - ∏ i, b i| ≤ s * η := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
      (fun i => hab i.succ)
    have hA0 : 0 ≤ ∏ i : Fin n, a i.succ := Finset.prod_nonneg fun i _ => (ha i.succ).1
    have hA1 : ∏ i : Fin n, a i.succ ≤ 1 :=
      Finset.prod_le_one (fun i _ => (ha i.succ).1) (fun i _ => (ha i.succ).2)
    have hb0 := hb 0
    have hab0 := hab 0
    have hη : 0 ≤ η := (abs_nonneg _).trans hab0
    have hA : |∏ i : Fin n, a i.succ| ≤ 1 := by rw [abs_of_nonneg hA0]; exact hA1
    have hB : |b 0| ≤ 1 := by rw [abs_of_nonneg hb0.1]; exact hb0.2
    have key : a 0 * ∏ i : Fin n, a i.succ - b 0 * ∏ i : Fin n, b i.succ =
        (a 0 - b 0) * ∏ i : Fin n, a i.succ +
          b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ) := by ring
    rw [key]
    calc |(a 0 - b 0) * ∏ i : Fin n, a i.succ + b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)|
        ≤ |(a 0 - b 0) * ∏ i : Fin n, a i.succ| +
            |b 0 * (∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ)| := abs_add_le _ _
      _ = |a 0 - b 0| * |∏ i : Fin n, a i.succ| +
            |b 0| * |∏ i : Fin n, a i.succ - ∏ i : Fin n, b i.succ| := by
          rw [abs_mul, abs_mul]
      _ ≤ η * 1 + 1 * (n * η) := by
          gcongr
      _ = ((n + 1 : ℕ) : ℝ) * η := by push_cast; ring

/-- Bhattacharyya coefficient of product distributions. -/
lemma bhatt (P Q : Ω → ℝ) (s : ℕ) :
    ∑ z : Fin s → Ω, ∏ i, Real.sqrt (P (z i) * Q (z i)) =
      (∑ ω, Real.sqrt (P ω * Q ω)) ^ s := by
  rw [← Fintype.prod_sum (fun (_ : Fin s) ω => Real.sqrt (P ω * Q ω)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

lemma hell_sq (P Q : Ω → ℝ) (hP : IsDist P) (hQ : IsDist Q) :
    hell P Q ^ 2 = 2 - 2 * ∑ ω, Real.sqrt (P ω * Q ω) := by
  unfold hell
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h : ∀ ω, (Real.sqrt (P ω) - Real.sqrt (Q ω)) ^ 2 =
      P ω + Q ω - 2 * Real.sqrt (P ω * Q ω) := by
    intro ω
    rw [sub_sq, Real.sq_sqrt (hP.1 ω), Real.sq_sqrt (hQ.1 ω), Real.sqrt_mul (hP.1 ω)]
    ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hP.2, hQ.2]
  ring

lemma prod_sum_one (P : Ω → ℝ) (hP : IsDist P) (s : ℕ) :
    ∑ z : Fin s → Ω, ∏ i, P (z i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin s) ω => P ω), hP.2, Finset.prod_const_one]

lemma sqrt_prod {s : ℕ} (f : Fin s → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∏ i, f i) = ∏ i, Real.sqrt (f i) := by
  rw [← Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg (f i)), ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (hf i)]

/-- Total variation controls expectations of `[0,1]`-valued functions. -/
lemma tv_bound {Z : Type} [Fintype Z] (μ ν f : Z → ℝ) (hμ : ∑ z, μ z = 1) (hν : ∑ z, ν z = 1)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : ∑ z, μ z * f z ≤ ∑ z, ν z * f z + tv μ ν := by
  have h : ∀ z, (μ z - ν z) * f z ≤ (|μ z - ν z| + (μ z - ν z)) / 2 := by
    intro z
    rcases le_or_gt 0 (μ z - ν z) with hd | hd
    · rw [abs_of_nonneg hd]
      nlinarith [(hf z).1, (hf z).2]
    · rw [abs_of_neg hd]
      nlinarith [(hf z).1, (hf z).2]
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h z
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ, hν] at hsum
  have e : ∑ z, (μ z - ν z) * f z = ∑ z, μ z * f z - ∑ z, ν z * f z := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  rw [e] at hsum
  unfold tv
  linarith

/-- `(1 - x/2)^s ≤ exp(-s x/2)` for `0 ≤ 1 - x/2`. -/
lemma pow_le_exp (x : ℝ) (hx : 0 ≤ 1 - x / 2) (s : ℕ) :
    (1 - x / 2) ^ s ≤ Real.exp (-(s * x / 2)) := by
  have h1 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
    have := Real.add_one_le_exp (-(x / 2)); linarith
  calc (1 - x / 2) ^ s ≤ Real.exp (-(x / 2)) ^ s := pow_le_pow_left₀ hx h1 s
    _ = Real.exp (-(s * x / 2)) := by
        rw [← Real.exp_nat_mul]; ring_nf


/-- `P_k^{⊗s}`-probability that `P_j^{⊗s}` is at least half of `P_k^{⊗s}`. -/
lemma half_ratio_bound (Pk Pj : Ω → ℝ) (hk : IsDist Pk) (hj : IsDist Pj) (s : ℕ) :
    ∑ z : Fin s → Ω, (∏ i, Pk (z i)) *
        (if (∏ i, Pk (z i)) / 2 ≤ ∏ i, Pj (z i) then 1 else 0) ≤
      Real.sqrt 2 * Real.exp (-(s * hell Pk Pj ^ 2 / 2)) := by
  have hterm : ∀ z : Fin s → Ω, (∏ i, Pk (z i)) *
      (if (∏ i, Pk (z i)) / 2 ≤ ∏ i, Pj (z i) then 1 else 0) ≤
      Real.sqrt 2 * ∏ i, Real.sqrt (Pk (z i) * Pj (z i)) := by
    intro z
    have hk0 : 0 ≤ ∏ i, Pk (z i) := Finset.prod_nonneg fun i _ => hk.1 _
    have hj0 : 0 ≤ ∏ i, Pj (z i) := Finset.prod_nonneg fun i _ => hj.1 _
    have hs : 0 ≤ Real.sqrt 2 * ∏ i, Real.sqrt (Pk (z i) * Pj (z i)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)
    split_ifs with hc
    · rw [mul_one, ← sqrt_prod _ (fun i => mul_nonneg (hk.1 _) (hj.1 _)), Finset.prod_mul_distrib,
        ← Real.sqrt_mul (by norm_num)]
      apply Real.le_sqrt_of_sq_le
      nlinarith
    · rw [mul_zero]; exact hs
  calc ∑ z : Fin s → Ω, (∏ i, Pk (z i)) *
        (if (∏ i, Pk (z i)) / 2 ≤ ∏ i, Pj (z i) then 1 else 0)
      ≤ ∑ z : Fin s → Ω, Real.sqrt 2 * ∏ i, Real.sqrt (Pk (z i) * Pj (z i)) :=
        Finset.sum_le_sum fun z _ => hterm z
    _ = Real.sqrt 2 * (1 - hell Pk Pj ^ 2 / 2) ^ s := by
        rw [← Finset.mul_sum, bhatt, hell_sq Pk Pj hk hj]
        congr 2
        ring
    _ ≤ Real.sqrt 2 * Real.exp (-(s * hell Pk Pj ^ 2 / 2)) := by
        gcongr
        apply pow_le_exp
        rw [hell_sq Pk Pj hk hj]
        have : 0 ≤ ∑ ω, Real.sqrt (Pk ω * Pj ω) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        linarith


section main

variable {J : Type} [Fintype J] [LinearOrder J] [Nonempty J]

/-- The pointwise event inclusion. -/
lemma event_incl (P Pt : J → Ω → ℝ) (hP : ∀ j, IsDist (P j)) (hPt : ∀ j z, 0 ≤ Pt j z ∧ Pt j z ≤ 1)
    (η : ℝ) (hPtP : ∀ j z, |Pt j z - P j z| ≤ η) (s : ℕ) (k : J) (γ : ℝ) (z : Fin s → Ω) :
    (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ then (1 : ℝ) else 0) ≤
      (if ∏ i, P k (z i) ≤ 4 * s * η then 1 else 0) +
        ∑ j ∈ Finset.univ.filter (fun j => hell (P k) (P j) ^ 2 > γ),
          (if (∏ i, P k (z i)) / 2 ≤ ∏ i, P j (z i) then 1 else 0) := by
  classical
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j => hell (P k) (P j) ^ 2 > γ),
      (if (∏ i, P k (z i)) / 2 ≤ ∏ i, P j (z i) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  split_ifs with hb hq
  · linarith
  · -- the estimator is a bad index, and its likelihood is large
    set jh := firstArgmax fun j => ∏ i, Pt j (z i) with hjh
    have hmax : ∏ i, Pt k (z i) ≤ ∏ i, Pt jh (z i) :=
      firstArgmax_spec (fun j => ∏ i, Pt j (z i)) k
    have hclose : ∀ j, |∏ i, Pt j (z i) - ∏ i, P j (z i)| ≤ s * η := fun j =>
      prod_diff _ _ (fun i => hPt j (z i)) (fun i => ⟨(hP j).1 _, dist_le_one _ (hP j) _⟩) η
        (fun i => hPtP j (z i))
    have h1 := abs_le.mp (hclose jh)
    have h2 := abs_le.mp (hclose k)
    have hhalf : (∏ i, P k (z i)) / 2 ≤ ∏ i, P jh (z i) := by
      push Not at hq
      linarith [h1.1, h1.2, h2.1, h2.2]
    have hmem : jh ∈ Finset.univ.filter (fun j => hell (P k) (P j) ^ 2 > γ) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hb⟩
    have := Finset.single_le_sum (f := fun j =>
      (if (∏ i, P k (z i)) / 2 ≤ ∏ i, P j (z i) then (1 : ℝ) else 0))
      (fun j _ => by split_ifs <;> norm_num) hmem
    simp only [hhalf, if_true] at this
    linarith
  · linarith
  · linarith

lemma part1 (M N : ℕ) (hM : Fintype.card J ≤ M) (hN : Fintype.card Ω = N)
    (P Pt : J → Ω → ℝ) (hP : ∀ j, IsDist (P j)) (hPt : ∀ j z, 0 ≤ Pt j z ∧ Pt j z ≤ 1)
    (η : ℝ) (hη : 0 < η) (hPtP : ∀ j z, |Pt j z - P j z| ≤ η)
    (s : ℕ) (μ : (Fin s → Ω) → ℝ) (hμ : IsDist μ) (k : J) (ξ : ℝ)
    (hξ : tv μ (prodDist (P k) s) ≤ ξ) (γ : ℝ) :
    ∑ z, μ z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ then 1 else 0)
      ≤ 4 * s * (N : ℝ) ^ s * η + Real.sqrt 2 * M * Real.exp (-(s * γ / 2)) + ξ := by
  classical
  set B := Finset.univ.filter (fun j => hell (P k) (P j) ^ 2 > γ) with hB
  set c : ℝ := 4 * s * η with hc
  have hc0 : 0 ≤ c := by positivity
  set Qk : (Fin s → Ω) → ℝ := fun z => ∏ i, P k (z i) with hQk
  have hQk0 : ∀ z, 0 ≤ Qk z := fun z => Finset.prod_nonneg fun i _ => (hP k).1 _
  -- step A: from μ to the product law
  have hA : ∑ z, μ z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ
      then (1 : ℝ) else 0) ≤
      ∑ z, Qk z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ
        then (1 : ℝ) else 0) + ξ := by
    have := tv_bound μ (prodDist (P k) s)
      (fun z => if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ then 1 else 0)
      hμ.2 (prod_sum_one (P k) (hP k) s) (fun z => by split_ifs <;> norm_num)
    have hpd : prodDist (P k) s = Qk := rfl
    rw [hpd] at this hξ
    linarith
  -- step B: the event inclusion, summed against the product law
  have hB1 : ∑ z, Qk z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ
      then (1 : ℝ) else 0) ≤
      ∑ z, Qk z * (if Qk z ≤ c then 1 else 0) +
        ∑ j ∈ B, ∑ z, Qk z * (if Qk z / 2 ≤ ∏ i, P j (z i) then 1 else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (event_incl P Pt hP hPt η hPtP s k γ z) (hQk0 z)
  have hB2 : ∑ z, Qk z * (if Qk z ≤ c then 1 else 0) ≤ (N : ℝ) ^ s * c := by
    calc ∑ z, Qk z * (if Qk z ≤ c then 1 else 0) ≤ ∑ _z : Fin s → Ω, c :=
          Finset.sum_le_sum fun z _ => by split_ifs with h <;> [linarith; linarith]
      _ = (N : ℝ) ^ s * c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hN,
            nsmul_eq_mul]
          push_cast; ring
  have hB3 : ∑ j ∈ B, ∑ z, Qk z * (if Qk z / 2 ≤ ∏ i, P j (z i) then 1 else 0) ≤
      M * (Real.sqrt 2 * Real.exp (-(s * γ / 2))) := by
    calc ∑ j ∈ B, ∑ z, Qk z * (if Qk z / 2 ≤ ∏ i, P j (z i) then 1 else 0)
        ≤ ∑ j ∈ B, Real.sqrt 2 * Real.exp (-(s * γ / 2)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjB : hell (P k) (P j) ^ 2 > γ := (Finset.mem_filter.mp hj).2
          calc ∑ z, Qk z * (if Qk z / 2 ≤ ∏ i, P j (z i) then 1 else 0)
              ≤ Real.sqrt 2 * Real.exp (-(s * hell (P k) (P j) ^ 2 / 2)) :=
                half_ratio_bound (P k) (P j) (hP k) (hP j) s
            _ ≤ Real.sqrt 2 * Real.exp (-(s * γ / 2)) := by
                gcongr
      _ = B.card * (Real.sqrt 2 * Real.exp (-(s * γ / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (Real.sqrt 2 * Real.exp (-(s * γ / 2))) := by
          gcongr
          have h1 : B.card ≤ Fintype.card J := Finset.card_le_univ B
          exact_mod_cast h1.trans hM
  have : 4 * (s : ℝ) * (N : ℝ) ^ s * η = (N : ℝ) ^ s * c := by rw [hc]; ring
  rw [this]
  linarith

end main

end L53aux

open L53aux in
/-- **Lemma 5.3**, arXiv:2609.30253v1, p. 18. -/
theorem solution {J Ω : Type} [Fintype J] [LinearOrder J] [Nonempty J] [Fintype Ω]
    (M N : ℕ) (hM : Fintype.card J ≤ M) (hN : Fintype.card Ω = N)
    (P Pt : J → Ω → ℝ) (hP : ∀ j, IsDist (P j)) (hPt : ∀ j z, 0 ≤ Pt j z ∧ Pt j z ≤ 1)
    (η : ℝ) (hη : 0 < η) (hPtP : ∀ j z, |Pt j z - P j z| ≤ η)
    (s : ℕ) (hs : 1 ≤ s) (μ : (Fin s → Ω) → ℝ) (hμ : IsDist μ) (k : J) (ξ : ℝ)
    (hξ : tv μ (prodDist (P k) s) ≤ ξ) :
    (∀ γ : ℝ, 0 < γ → γ < 2 →
      ∑ z, μ z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ then 1 else 0)
        ≤ 4 * s * (N : ℝ) ^ s * η + Real.sqrt 2 * M * Real.exp (-(s * γ / 2)) + ξ) ∧
    (∀ γ β : ℝ, 0 < γ → γ < 2 → 0 < β → β < 1 →
      (s : ℝ) ≥ (2 / γ) * (Real.log M + Real.log (3 * Real.sqrt 2 / β)) →
      η ≤ β / (12 * s * (N : ℝ) ^ s) → ξ ≤ β / 3 →
      ∑ z, μ z * (if hell (P k) (P (firstArgmax fun j => ∏ i, Pt j (z i))) ^ 2 > γ then 1 else 0)
        ≤ β) := by
  have hp1 := fun γ => part1 M N hM hN P Pt hP hPt η hη hPtP s μ hμ k ξ hξ γ
  refine ⟨fun γ _ _ => hp1 γ, ?_⟩
  intro γ β hγ0 hγ2 hβ0 hβ1 hsγ hηβ hξβ
  have h1 := hp1 γ
  -- sizes
  have hJ1 : 1 ≤ Fintype.card J := Fintype.card_pos
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hJ1.trans hM
  have hΩ : Nonempty Ω := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := (hP k).2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    norm_num at this
  have hN1 : (1 : ℝ) ≤ N := by
    rw [← hN]; exact_mod_cast Fintype.card_pos
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hNs : (1 : ℝ) ≤ (N : ℝ) ^ s := one_le_pow₀ hN1
  -- first term
  have t1 : 4 * s * (N : ℝ) ^ s * η ≤ β / 3 := by
    have hpos : 0 < 12 * (s : ℝ) * (N : ℝ) ^ s := by positivity
    have := mul_le_mul_of_nonneg_left hηβ (le_of_lt (by positivity : (0 : ℝ) < 4 * s * (N : ℝ) ^ s))
    calc 4 * s * (N : ℝ) ^ s * η ≤ 4 * s * (N : ℝ) ^ s * (β / (12 * s * (N : ℝ) ^ s)) := this
      _ = β / 3 := by field_simp; ring
  -- second term
  have t2 : Real.sqrt 2 * M * Real.exp (-(s * γ / 2)) ≤ β / 3 := by
    have hlog : Real.log M + Real.log (3 * Real.sqrt 2 / β) ≤ s * γ / 2 := by
      have := mul_le_mul_of_nonneg_left hsγ (le_of_lt (by positivity : (0 : ℝ) < γ / 2))
      have e : γ / 2 * (2 / γ * (Real.log M + Real.log (3 * Real.sqrt 2 / β))) =
          Real.log M + Real.log (3 * Real.sqrt 2 / β) := by field_simp
      rw [e] at this
      linarith
    have hexp : Real.exp (-(s * γ / 2)) ≤ Real.exp (-(Real.log M + Real.log (3 * Real.sqrt 2 / β))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hval : Real.exp (-(Real.log M + Real.log (3 * Real.sqrt 2 / β))) =
        β / (3 * Real.sqrt 2 * M) := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by positivity)]
      field_simp
    rw [hval] at hexp
    have hsq : 0 < Real.sqrt 2 := by positivity
    calc Real.sqrt 2 * M * Real.exp (-(s * γ / 2)) ≤ Real.sqrt 2 * M * (β / (3 * Real.sqrt 2 * M)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = β / 3 := by field_simp
  linarith
