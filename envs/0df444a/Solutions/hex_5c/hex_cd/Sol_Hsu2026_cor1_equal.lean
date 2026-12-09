-- Prove2me | solution 1 for Hsu2026.cor1_equal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:51:31.715784+00:00
-- url     : https://prove2.me/submissions/e36c8f2f-6b07-43b4-a77a-d28d27270ec6

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma be_row_le {n : ℕ} (A B : Mat n) (i : Fin n) : l1norm (A i - B i) ≤ rowDist A B := by
  unfold rowDist
  exact le_ciSup (Set.finite_range fun i => l1norm (A i - B i)).bddAbove i

lemma be_cross {n : ℕ} (p q : Fin n → ℝ) (hp : IsProbRow p) (hq : IsProbRow q) :
    ∑ l, |p l - q l| = 2 - 2 * overlap p q := by
  have key : ∀ j, |p j - q j| = p j + q j - 2 * min (p j) (q j) := by
    intro j
    rcases le_total (p j) (q j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold overlap
  simp_rw [key]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]
  ring

lemma hsu_block_estimate {n : ℕ} {μ ν : Fin n → ℝ} (hμ : IsProbRow μ) (hν : IsProbRow ν)
    {A B : Mat n} (hA : IsStochastic A) (hB : IsStochastic B) {a lam : ℝ}
    (ha : ∀ i j, a ≤ overlap (A i) (B j))
    (hsens : rowDist A B ≤ lam * l1norm (μ - ν)) :
    l1norm (Matrix.vecMul μ A - Matrix.vecMul ν B) ≤
      (1 - a + lam * (1 - l1norm (μ - ν) / 2)) * l1norm (μ - ν) := by
  set m : Fin n → ℝ := fun i => min (μ i) (ν i) with hm
  set p : Fin n → ℝ := fun i => μ i - m i with hp
  set q : Fin n → ℝ := fun i => ν i - m i with hq
  have hp0 : ∀ i, 0 ≤ p i := fun i => by simp [hp, hm]
  have hq0 : ∀ i, 0 ≤ q i := fun i => by simp [hq, hm]
  have hm0 : ∀ i, 0 ≤ m i := fun i => le_min (hμ.1 i) (hν.1 i)
  have habs : ∀ i, |(μ - ν) i| = p i + q i := by
    intro i
    simp only [Pi.sub_apply, hp, hq, hm]
    rcases le_total (μ i) (ν i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  set s := ∑ i, p i with hs
  have hsq : ∑ i, q i = s := by
    have h1 : ∑ i, q i = ∑ i, ν i - ∑ i, m i := by simp [hq, Finset.sum_sub_distrib]
    have h2 : s = ∑ i, μ i - ∑ i, m i := by simp [hs, hp, Finset.sum_sub_distrib]
    rw [h1, h2, hμ.2, hν.2]
  have hD : l1norm (μ - ν) = 2 * s := by
    unfold l1norm; simp_rw [habs]; rw [Finset.sum_add_distrib, hsq, ← hs]; ring
  have hsm : ∑ i, m i = 1 - s := by
    have h2 : s = ∑ i, μ i - ∑ i, m i := by simp [hs, hp, Finset.sum_sub_distrib]
    rw [hμ.2] at h2; linarith
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hp0 i
  have hs1 : s ≤ 1 := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hm0 i
    linarith
  set R := rowDist A B with hR
  set Y := ∑ l, |∑ i, p i * A i l - ∑ j, q j * B j l| with hY
  -- decomposition of each coordinate
  have hcoord : ∀ l, (Matrix.vecMul μ A - Matrix.vecMul ν B) l =
      ∑ i, m i * (A i l - B i l) + (∑ i, p i * A i l - ∑ j, q j * B j l) := by
    intro l
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct]
    have e1 : ∀ i, μ i = m i + p i := fun i => by simp [hp]
    have e2 : ∀ i, ν i = m i + q i := fun i => by simp [hq]
    simp_rw [e1, e2, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hbound1 : l1norm (Matrix.vecMul μ A - Matrix.vecMul ν B) ≤ (1 - s) * R + Y := by
    unfold l1norm
    simp_rw [hcoord]
    calc ∑ l, |∑ i, m i * (A i l - B i l) + (∑ i, p i * A i l - ∑ j, q j * B j l)|
        ≤ ∑ l, (∑ i, m i * |A i l - B i l| + |∑ i, p i * A i l - ∑ j, q j * B j l|) := by
          apply Finset.sum_le_sum; intro l _
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro i _
          rw [abs_mul, abs_of_nonneg (hm0 i)]
      _ = ∑ i, m i * l1norm (A i - B i) + Y := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl; intro i _
          rw [l1norm, Finset.mul_sum]; rfl
      _ ≤ ∑ i, m i * R + Y := by
          gcongr with i
          · exact hm0 i
          · exact be_row_le A B i
      _ = (1 - s) * R + Y := by rw [← Finset.sum_mul, hsm]
  have hY : Y ≤ s * (2 - 2 * a) := by
    rcases eq_or_lt_of_le hs0 with h0 | hpos
    · have hp' : ∀ i, p i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp0 i)).1 h0.symm i (Finset.mem_univ _)
      have hq' : ∀ i, q i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq0 i)).1 (hsq.trans h0.symm) i
          (Finset.mem_univ _)
      simp [hY, hp', hq', ← h0]
    · have hkey : ∀ l, s * (∑ i, p i * A i l - ∑ j, q j * B j l) =
          ∑ i, ∑ j, p i * q j * (A i l - B j l) := by
        intro l
        have : ∑ i, ∑ j, p i * q j * (A i l - B j l) =
            (∑ i, p i * A i l) * (∑ j, q j) - (∑ i, p i) * (∑ j, q j * B j l) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          ring
        rw [this, hsq, ← hs]; ring
      have hsY : s * Y ≤ s * (s * (2 - 2 * a)) := by
        calc s * Y = ∑ l, |s * (∑ i, p i * A i l - ∑ j, q j * B j l)| := by
              rw [hY, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro l _
              rw [abs_mul, abs_of_nonneg hs0]
          _ = ∑ l, |∑ i, ∑ j, p i * q j * (A i l - B j l)| := by simp_rw [hkey]
          _ ≤ ∑ l, ∑ i, ∑ j, p i * q j * |A i l - B j l| := by
              apply Finset.sum_le_sum; intro l _
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              apply Finset.sum_le_sum; intro i _
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              apply Finset.sum_congr rfl; intro j _
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hp0 i) (hq0 j))]
          _ = ∑ i, ∑ j, p i * q j * (2 - 2 * overlap (A i) (B j)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.mul_sum]
              have hAi : IsProbRow (A i) := ⟨fun l => hA.1 i l, hA.2 i⟩
              have hBj : IsProbRow (B j) := ⟨fun l => hB.1 j l, hB.2 j⟩
              rw [be_cross _ _ hAi hBj]
          _ ≤ ∑ i, ∑ j, p i * q j * (2 - 2 * a) := by
              gcongr with i _ j _
              · exact mul_nonneg (hp0 i) (hq0 j)
              · exact ha i j
          _ = s * (s * (2 - 2 * a)) := by
              have : ∀ i, ∑ j, p i * q j * (2 - 2 * a) = p i * (s * (2 - 2 * a)) := by
                intro i
                rw [← hsq, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro j _; ring
              simp_rw [this]
              rw [← Finset.sum_mul, ← hs]
      exact le_of_mul_le_mul_left hsY hpos
  rw [hD]
  rw [hD] at hsens
  have hR0 : R ≤ lam * (2 * s) := hsens
  have h1s : 0 ≤ 1 - s := by linarith
  have := mul_le_mul_of_nonneg_left hR0 h1s
  nlinarith

lemma cs_chain_prob {n : ℕ} (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (μ : Fin n → ℝ) (hμ : IsProbRow μ) :
    IsProbRow (chainMap P μ) := by
  have hst := hP μ hμ
  refine ⟨fun j => ?_, ?_⟩
  · unfold chainMap
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hst.1 i j)
  · unfold chainMap
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hst.2, mul_one, hμ.2]

lemma cs_iter_prob {n : ℕ} (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (μ : Fin n → ℝ) (hμ : IsProbRow μ) (t : ℕ) :
    IsProbRow ((chainMap P)^[t] μ) := by
  induction t with
  | zero => simpa using hμ
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact cs_chain_prob P hP _ ih

lemma cs_mul_stoch {n : ℕ} (M A : Mat n) (hM : IsStochastic M) (hA : IsStochastic A) :
    IsStochastic (M * A) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (hM.1 i m) (hA.1 m j)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hA.2, mul_one, hM.2]

lemma cs_prodSeq {n : ℕ} (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (μ : Fin n → ℝ) (hμ : IsProbRow μ) (L : ℕ) :
    IsStochastic (prodSeq P L μ) ∧ (chainMap P)^[L] μ = Matrix.vecMul μ (prodSeq P L μ) := by
  induction L with
  | zero =>
    refine ⟨⟨fun i j => ?_, fun i => ?_⟩, ?_⟩
    · simp only [prodSeq, List.ofFn_zero, List.prod_nil, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [prodSeq, Matrix.one_apply]
    · simp [prodSeq]
  | succ L ih =>
    have hsplit : prodSeq P (L + 1) μ = prodSeq P L μ * P ((chainMap P)^[L] μ) := by
      simp only [prodSeq]
      rw [List.ofFn_succ', List.prod_concat]
      rfl
    rw [hsplit]
    refine ⟨cs_mul_stoch _ _ ih.1 (hP _ (cs_iter_prob P hP μ hμ L)), ?_⟩
    rw [Function.iterate_succ_apply', ← Matrix.vecMul_vecMul, ← ih.2]
    rfl

lemma cs_l1_le_two {n : ℕ} (μ ν : Fin n → ℝ) (hμ : IsProbRow μ) (hν : IsProbRow ν) :
    l1norm (μ - ν) ≤ 2 := by
  unfold l1norm
  calc ∑ i, |(μ - ν) i| ≤ ∑ i, (μ i + ν i) := by
        apply Finset.sum_le_sum; intro i _
        simp only [Pi.sub_apply]
        rw [abs_le]; constructor <;> linarith [hμ.1 i, hν.1 i]
    _ = 2 := by rw [Finset.sum_add_distrib, hμ.2, hν.2]; norm_num

lemma cs_l1_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ l1norm v :=
  Finset.sum_nonneg fun i _ => abs_nonneg _

lemma cs_l1_eq_zero {n : ℕ} (v w : Fin n → ℝ) (h : l1norm (v - w) = 0) : v = w := by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg ((v - w) i))).1 h i
    (Finset.mem_univ _)
  simp only [Pi.sub_apply, abs_eq_zero] at this
  linarith

lemma cs_dist_le {n : ℕ} (v w : Fin n → ℝ) : dist v w ≤ l1norm (v - w) := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (cs_l1_nonneg _)).2
  intro i
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j => |(v - w) j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)

lemma cs_l1_le_dist {n : ℕ} (v w : Fin n → ℝ) : l1norm (v - w) ≤ n * dist v w := by
  rw [dist_eq_norm]
  unfold l1norm
  calc ∑ i, |(v - w) i| ≤ ∑ _i : Fin n, ‖v - w‖ := by
        apply Finset.sum_le_sum; intro i _
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (v - w) i
    _ = n * ‖v - w‖ := by simp

lemma cs_simplex_closed (n : ℕ) : IsClosed {μ : Fin n → ℝ | IsProbRow μ} := by
  have h1 : {μ : Fin n → ℝ | IsProbRow μ} =
      (⋂ i, {μ : Fin n → ℝ | 0 ≤ μ i}) ∩ {μ | ∑ i, μ i = 1} := by
    ext μ; simp [IsProbRow]
  rw [h1]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

lemma ce_contOn {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (s : Set (Fin n → ℝ))
    (hf : ∀ x ∈ s, ∀ y ∈ s, l1norm (f x - f y) ≤ l1norm (x - y)) : ContinuousOn f s := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (n + 1), by positivity, fun y hy hd => ?_⟩
  calc dist (f y) (f x) ≤ l1norm (f y - f x) := cs_dist_le _ _
    _ ≤ l1norm (y - x) := hf y hy x hx
    _ ≤ n * dist y x := cs_l1_le_dist _ _
    _ ≤ n * (ε / (n + 1)) := by gcongr
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

lemma ce_l1_cont (n : ℕ) : Continuous (fun v : Fin n → ℝ => l1norm v) := by
  unfold l1norm
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).abs

theorem solution {n : ℕ} (hn : 2 ≤ n) (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (hcont : ContinuousOn P {μ | IsProbRow μ})
    (L : ℕ) (hL : 1 ≤ L) (b : ℝ) (hb : 0 < b)
    (hov : ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      b ≤ overlap (prodSeq P L μ i) (prodSeq P L ν j))
    (hsens : ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq P L μ) (prodSeq P L ν) ≤ b * l1norm (μ - ν)) :
    ∃ π, IsProbRow π ∧ chainMap P π = π ∧
      (∀ π', IsProbRow π' → chainMap P π' = π' → π' = π) ∧
      ∀ μ, IsProbRow μ → ∀ k : ℕ,
        l1norm ((chainMap P)^[k] μ - π) ≤ 2 / (1 + b * ((k / L : ℕ) : ℝ)) := by
  set T := chainMap P with hT
  set Δ := {μ : Fin n → ℝ | IsProbRow μ} with hΔ
  set e0 : Fin n → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0 with he0
  have he0p : IsProbRow e0 := by
    refine ⟨fun i => by simp only [he0]; split_ifs <;> norm_num, ?_⟩
    simp [he0]
  have hb1 : b ≤ 1 := by
    have hb := hov e0 e0 he0p he0p ⟨0, by omega⟩ ⟨0, by omega⟩
    have hst := (cs_prodSeq P hP e0 he0p L).1
    have : overlap (prodSeq P L e0 ⟨0, by omega⟩) (prodSeq P L e0 ⟨0, by omega⟩) ≤ 1 := by
      unfold overlap
      calc ∑ j, min (prodSeq P L e0 ⟨0, by omega⟩ j) (prodSeq P L e0 ⟨0, by omega⟩ j)
          ≤ ∑ j, prodSeq P L e0 ⟨0, by omega⟩ j := Finset.sum_le_sum fun j _ => min_le_left _ _
        _ = 1 := hst.2 _
    linarith
  have hcon : ∀ μ ν, IsProbRow μ → IsProbRow ν →
      l1norm (T^[L] μ - T^[L] ν) ≤ l1norm (μ - ν) - b * l1norm (μ - ν) ^ 2 / 2 := by
    intro μ ν hμ hν
    obtain ⟨hAμ, eμ⟩ := cs_prodSeq P hP μ hμ L
    obtain ⟨hAν, eν⟩ := cs_prodSeq P hP ν hν L
    rw [eμ, eν]
    have := hsu_block_estimate hμ hν hAμ hAν (hov μ ν hμ hν) (hsens μ ν hμ hν)
    refine this.trans (le_of_eq ?_)
    ring
  have hcon' : ∀ μ ν, IsProbRow μ → IsProbRow ν →
      l1norm (T^[L] μ - T^[L] ν) ≤ l1norm (μ - ν) := by
    intro μ ν hμ hν
    have := hcon μ ν hμ hν
    have : 0 ≤ b * l1norm (μ - ν) ^ 2 / 2 := by positivity
    linarith
  have hTL : ∀ μ, IsProbRow μ → IsProbRow (T^[L] μ) := fun μ hμ => cs_iter_prob P hP μ hμ L
  have hfixuniq : ∀ x y, IsProbRow x → IsProbRow y → T^[L] x = x → T^[L] y = y → x = y := by
    intro x y hx hy hxf hyf
    have h := hcon x y hx hy
    rw [hxf, hyf] at h
    have h0 := cs_l1_nonneg (x - y)
    have : l1norm (x - y) ^ 2 = 0 := by
      have : b * l1norm (x - y) ^ 2 ≤ 0 := by linarith
      have h2 : 0 ≤ l1norm (x - y) ^ 2 := sq_nonneg _
      nlinarith
    exact cs_l1_eq_zero x y (pow_eq_zero_iff (two_ne_zero) |>.1 this)
  -- existence via minimizing the displacement
  have hfc : ContinuousOn (T^[L]) Δ := ce_contOn _ _ fun x hx y hy => hcon' x y hx hy
  have hφc : ContinuousOn (fun x => l1norm (x - T^[L] x)) Δ :=
    (ce_l1_cont n).comp_continuousOn (continuousOn_id.sub hfc)
  have hΔc : IsCompact Δ := by
    apply (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
      (cs_simplex_closed n)
    intro μ hμ
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro i
    refine ⟨hμ.1 i, ?_⟩
    have := Finset.single_le_sum (f := μ) (fun j _ => hμ.1 j) (Finset.mem_univ i)
    rw [hμ.2] at this; exact this
  obtain ⟨π, hπp, hmin⟩ := hΔc.exists_isMinOn ⟨e0, he0p⟩ hφc
  have hπfix : T^[L] π = π := by
    by_contra hne
    set d := l1norm (π - T^[L] π) with hd
    have hd0 : 0 < d := by
      rcases (cs_l1_nonneg (π - T^[L] π)).lt_or_eq with h | h
      · exact h
      · exact absurd (cs_l1_eq_zero _ _ h.symm).symm hne
    have h1 := hcon π (T^[L] π) hπp (hTL π hπp)
    have h2 : d ≤ l1norm (T^[L] π - T^[L] (T^[L] π)) := hmin (hTL π hπp)
    rw [← hd] at h1
    nlinarith [mul_pos hb (mul_pos hd0 hd0)]
  have hcomm : ∀ x, T^[L] (T x) = T (T^[L] x) := by
    intro x
    rw [← Function.iterate_succ_apply' T L x, ← Function.iterate_succ_apply T L x]
  refine ⟨π, hπp, ?_, ?_, ?_⟩
  · have hTπ : IsProbRow (T π) := cs_chain_prob P hP π hπp
    apply hfixuniq _ _ hTπ hπp _ hπfix
    rw [hcomm, hπfix]
  · intro π' hπ' hfix
    apply hfixuniq _ _ hπ' hπp _ hπfix
    exact Function.iterate_fixed hfix L
  · intro μ hμ k
    have hpow : ∀ q x, IsProbRow x →
        IsProbRow ((T^[L])^[q] x) ∧ l1norm ((T^[L])^[q] x - π) * (1 + b * q) ≤ 2 := by
      intro q
      induction q with
      | zero =>
        intro x hx
        refine ⟨by simpa using hx, ?_⟩
        simpa using cs_l1_le_two _ _ hx hπp
      | succ q ih =>
        intro x hx
        obtain ⟨hxq, hq⟩ := ih x hx
        rw [Function.iterate_succ_apply']
        refine ⟨hTL _ hxq, ?_⟩
        set e := l1norm ((T^[L])^[q] x - π)
        have he0 : 0 ≤ e := cs_l1_nonneg _
        have he2 : e ≤ 2 := cs_l1_le_two _ _ hxq hπp
        have hstep : l1norm (T^[L] ((T^[L])^[q] x) - π) ≤ e - b * e ^ 2 / 2 := by
          have := hcon _ _ hxq hπp
          rw [hπfix] at this; exact this
        have he'0 := cs_l1_nonneg (T^[L] ((T^[L])^[q] x) - π)
        set e' := l1norm (T^[L] ((T^[L])^[q] x) - π)
        have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
        push_cast
        have hs : 1 ≤ 1 + b * q := by nlinarith
        have hA : 0 ≤ 1 - b * e / 2 := by nlinarith
        have hB : 0 ≤ 2 - e * (1 + b * q) := by linarith
        have hC : 0 ≤ e - b * e ^ 2 / 2 := le_trans he'0 hstep
        calc e' * (1 + b * (q + 1)) ≤ (e - b * e ^ 2 / 2) * (1 + b * q + b) := by
              have : 0 ≤ 1 + b * q + b := by linarith
              nlinarith
          _ ≤ 2 := by nlinarith [mul_nonneg hB hA, sq_nonneg (b * e), mul_nonneg hb.le he0]
    have hk : T^[k] μ = (T^[L])^[k / L] (T^[k % L] μ) := by
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.div_add_mod]
    rw [hk]
    have hx := cs_iter_prob P hP μ hμ (k % L)
    have := (hpow (k / L) _ hx).2
    have hpos : 0 < 1 + b * ((k / L : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    exact this
