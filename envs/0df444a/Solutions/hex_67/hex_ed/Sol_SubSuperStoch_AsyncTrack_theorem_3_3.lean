-- Prove2me | solution 1 for SubSuperStoch.AsyncTrack.theorem_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:24:32.660338+00:00
-- url     : https://prove2.me/submissions/52d641ce-67f7-4239-b6e6-e0386ee3e326

import Mathlib
import Definitions.hex_f6.hex_bd.Def_SubSuperStoch_AsyncTrack_Matrix
import Definitions.hex_7c.hex_a0.Def_SubSuperStoch_AsyncTrack_SignedDigraph
import Definitions.hex_2b.hex_e0.Def_SubSuperStoch_AsyncTrack_AsyncModel

open SubSuperStoch.AsyncTrack Matrix

lemma ss32_prodFrom_succ {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (a m : ℕ) :
    prodFrom F a (m + 1) = F (a + m) * prodFrom F a m := by
  simp [prodFrom, List.range_succ]

open Classical in
lemma ss32_Mmat_apply {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (τ ψ : ℝ)
    (s : Fin n → ℕ → ℕ) (k : ℕ) (i j : Fin n) :
    Mmat a b τ ψ s k i j =
      (if i = j then 1 - (τ * ψ) * (∑ l, |if active s i k then a i l else 0|)
        - (τ * ψ) * (if active s i k then |b i| else 0) else 0)
      + (τ * ψ) * |if active s i k then a i j else 0| := by
  by_cases hij : i = j
  · subst hij; simp [Mmat]; rfl
  · simp [Mmat, hij]; rfl

open Classical in
lemma ss32_rowSum {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (τ ψ : ℝ)
    (s : Fin n → ℕ → ℕ) (k : ℕ) (i : Fin n) :
    ∑ j, Mmat a b τ ψ s k i j = 1 - (τ * ψ) * (if active s i k then |b i| else 0) := by
  simp only [ss32_Mmat_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ← Finset.mul_sum]
  ring

open Classical in
lemma ss32_entry {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (τ ψ : ℝ)
    (s : Fin n → ℕ → ℕ) (k : ℕ) (hc : 0 < τ * ψ) (dM : ℝ)
    (hdM : ∀ i, ∑ j, |a i j| + |b i| ≤ dM) (hcd : τ * ψ * dM < 1) (i j : Fin n) :
    (τ * ψ) * |if active s i k then a i j else 0| ≤ Mmat a b τ ψ s k i j ∧
      (i = j → 0 < Mmat a b τ ψ s k i j) := by
  rw [ss32_Mmat_apply]
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    have hS : ∑ l, |if active s i k then a i l else 0| ≤ ∑ l, |a i l| :=
      Finset.sum_le_sum fun l _ => by split_ifs <;> simp
    have hB : (if active s i k then |b i| else 0) ≤ |b i| := by split_ifs <;> simp
    have h1 := hdM i
    have h2 : τ * ψ * (∑ l, |if active s i k then a i l else 0| +
        (if active s i k then |b i| else 0)) ≤ τ * ψ * dM :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have h3 : 0 ≤ τ * ψ * |if active s i k then a i i else 0| := by positivity
    exact ⟨by nlinarith, fun _ => by nlinarith⟩
  · simp [hij]

lemma ss32_window {n : ℕ} (s : Fin n → ℕ → ℕ) (h : ℕ) (hs : IsAsyncInstants s h)
    (i : Fin n) (T : ℕ) : ∃ t, T ≤ t ∧ t < T + h ∧ active s i t := by
  obtain ⟨h1, hs⟩ := hs
  obtain ⟨h0, hmono, hgap⟩ := hs i
  by_cases hT : T = 0
  · exact ⟨0, by omega, by omega, ⟨0, h0⟩⟩
  -- largest index with s i j < T
  have hex : ∃ j, T ≤ s i j := ⟨T, hmono.id_le T⟩
  let j := Nat.find hex
  have hj : T ≤ s i j := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h; have := hj; rw [show j = 0 from h, h0] at this; omega
  obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hlt : s i j' < T := by
    by_contra hc; push Not at hc
    have := Nat.find_min hex (show j' < j by omega); exact this hc
  have := hgap j'
  rw [← hj'] at this
  exact ⟨s i j, hj, by omega, ⟨j, rfl⟩⟩

section Prod
variable {n : ℕ} (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
  (hM : ∀ t, (∀ i j, 0 ≤ M t i j) ∧ ∀ i, ∑ j, M t i j ≤ 1)
include hM

omit hM in
lemma ss32_rs_succ (t : ℕ) (i : Fin n) :
    ∑ j, prodFrom M k (t + 1) i j = ∑ l, M (k + t) i l * ∑ j, prodFrom M k t l j := by
  simp only [ss32_prodFrom_succ, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma ss32_inv (t : ℕ) :
    (∀ i j, 0 ≤ prodFrom M k t i j) ∧ ∀ i, ∑ j, prodFrom M k t i j ≤ 1 := by
  induction t with
  | zero =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simp only [prodFrom, List.range_zero, List.map_nil, List.reverse_nil, List.prod_nil]
      rw [Matrix.one_apply]; split_ifs <;> norm_num
    · simp [prodFrom, Matrix.one_apply]
  | succ t ih =>
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [ss32_prodFrom_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg ((hM _).1 _ _) (ih.1 _ _)
    · rw [ss32_rs_succ M k]
      calc ∑ l, M (k + t) i l * ∑ j, prodFrom M k t l j ≤ ∑ l, M (k + t) i l :=
            Finset.sum_le_sum fun l _ => mul_le_of_le_one_right ((hM _).1 _ _) (ih.2 l)
        _ ≤ 1 := (hM _).2 i

lemma ss32_spread (t : ℕ) (i l : Fin n) (hpos : 0 < M (k + t) i l)
    (hl : ∑ j, prodFrom M k t l j < 1) : ∑ j, prodFrom M k (t + 1) i j < 1 := by
  rw [ss32_rs_succ M k]
  have ih := ss32_inv M k hM t
  calc ∑ l, M (k + t) i l * ∑ j, prodFrom M k t l j < ∑ l, M (k + t) i l :=
        Finset.sum_lt_sum (fun l _ => mul_le_of_le_one_right ((hM _).1 _ _) (ih.2 l))
          ⟨l, Finset.mem_univ _, mul_lt_of_lt_one_right hpos hl⟩
    _ ≤ 1 := (hM _).2 i

lemma ss32_leader (t : ℕ) (i : Fin n) (hrow : ∑ j, M (k + t) i j < 1) :
    ∑ j, prodFrom M k (t + 1) i j < 1 := by
  rw [ss32_rs_succ M k]
  have ih := ss32_inv M k hM t
  calc ∑ l, M (k + t) i l * ∑ j, prodFrom M k t l j ≤ ∑ l, M (k + t) i l :=
        Finset.sum_le_sum fun l _ => mul_le_of_le_one_right ((hM _).1 _ _) (ih.2 l)
    _ < 1 := hrow

lemma ss32_persist (hdiag : ∀ t i, 0 < M t i i) (t t' : ℕ) (htt : t ≤ t') (i : Fin n)
    (hi : ∑ j, prodFrom M k t i j < 1) : ∑ j, prodFrom M k t' i j < 1 := by
  induction t', htt using Nat.le_induction with
  | base => exact hi
  | succ t' _ ih => exact ss32_spread M k hM t' i i (hdiag _ _) ih

end Prod

lemma ss32_walk {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (j i : Fin n)
    (hj : b j ≠ 0) (hji : Relation.ReflTransGen (fun u v => a v u ≠ 0) j i) :
    ∃ z, reachWithin a b z i := by
  suffices ∃ m : ℕ, ∃ c : ℕ → Fin n, b (c 0) ≠ 0 ∧ c m = i ∧
      ∀ t, t < m → a (c (t + 1)) (c t) ≠ 0 by
    obtain ⟨m, c, h0, hm, hc⟩ := this
    exact ⟨m + 1, m, c, le_rfl, h0, hm, hc⟩
  induction hji with
  | refl => exact ⟨0, fun _ => j, hj, rfl, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | @tail x y _ hxy ih =>
    obtain ⟨m, c, h0, hm, hc⟩ := ih
    refine ⟨m + 1, fun t => if t ≤ m then c t else y, by simpa using h0, by simp, ?_⟩
    intro t ht
    by_cases htm : t + 1 ≤ m
    · simp only [htm, show t ≤ m by omega, if_true]; exact hc t (by omega)
    · have : t = m := by omega
      subst this
      simp only [le_refl, if_true, show ¬ t + 1 ≤ t by omega, if_false, hm]
      exact hxy

theorem ss32_main {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (τ ψ : ℝ) (hτ : 0 < τ) (hψ : 0 < ψ) (s : Fin n → ℕ → ℕ) (h : ℕ)
    (hs : IsAsyncInstants s h)
    (dM : ℝ) (hdM : IsGreatest {x | ∃ i, x = ∑ j, |a i j| + |b i|} dM)
    (h37 : ψ < 1 / (τ * dM))
    (V₁ : Set (Fin n)) (hC1 : StructBalanced a b V₁) (hC2 : LeaderReachable a b)
    (P : ℕ) (hP : IsGreatest {z | ∃ i, IsLeast {m | reachWithin a b m i} z} P) :
    ∀ k, normInf (prodFrom (Mmat a b τ ψ s) k (P * h)) < 1 := by
  classical
  intro k
  have hc : 0 < τ * ψ := mul_pos hτ hψ
  have hdM' : ∀ i, ∑ j, |a i j| + |b i| ≤ dM := fun i => hdM.2 ⟨i, rfl⟩
  have hcd : τ * ψ * dM < 1 := by
    rcases le_or_gt dM 0 with hd | hd
    · have : 1 / (τ * dM) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonneg_of_nonpos hτ.le hd)
      linarith
    · rw [lt_div_iff₀ (mul_pos hτ hd)] at h37; linarith
  set M := Mmat a b τ ψ s with hMdef
  have hent := fun t => ss32_entry a b τ ψ s t hc dM hdM' hcd
  have hM : ∀ t, (∀ i j, 0 ≤ M t i j) ∧ ∀ i, ∑ j, M t i j ≤ 1 := by
    intro t
    refine ⟨fun i j => le_trans (by positivity) (hent t i j).1, fun i => ?_⟩
    rw [ss32_rowSum]
    have : 0 ≤ τ * ψ * (if active s i t then |b i| else 0) := by positivity
    linarith
  have hdiag : ∀ t i, 0 < M t i i := fun t i => (hent t i i).2 rfl
  have hedge : ∀ t i j, active s i t → a i j ≠ 0 → 0 < M t i j := fun t i j ha hne => by
    have := (hent t i j).1
    rw [if_pos ha] at this
    exact lt_of_lt_of_le (mul_pos hc (abs_pos.mpr hne)) this
  have hlead : ∀ t i, active s i t → b i ≠ 0 → ∑ j, M t i j < 1 := fun t i ha hne => by
    rw [ss32_rowSum, if_pos ha]
    have := mul_pos hc (abs_pos.mpr hne)
    linarith
  -- a walk from the leader of length m+1 drains row `c u` by step (u+1)h
  have hwalk : ∀ (m : ℕ) (c : ℕ → Fin n), b (c 0) ≠ 0 →
      (∀ t, t < m → a (c (t + 1)) (c t) ≠ 0) →
      ∀ u, u ≤ m → ∑ j, prodFrom M k ((u + 1) * h) (c u) j < 1 := by
    intro m c h0 hc u
    induction u with
    | zero =>
      intro _
      obtain ⟨t, ht0, ht, hact⟩ := ss32_window s h hs (c 0) k
      have h1 := ss32_leader M k hM (t - k) (c 0) (by
        rw [show k + (t - k) = t by omega]; exact hlead t _ hact h0)
      exact ss32_persist M k hM hdiag _ _ (by omega) _ h1
    | succ u ih =>
      intro hu
      have ih := ih (by omega)
      obtain ⟨t, ht1, ht2, hact⟩ := ss32_window s h hs (c (u + 1)) (k + (u + 1) * h)
      have h2 := ss32_persist M k hM hdiag _ (t - k) (by omega) _ ih
      have h1 := ss32_spread M k hM (t - k) (c (u + 1)) (c u) (by
        rw [show k + (t - k) = t by omega]; exact hedge t _ _ hact (hc u (by omega))) h2
      refine ss32_persist M k hM hdiag _ _ ?_ _ h1
      have : (u + 1 + 1) * h = (u + 1) * h + h := by ring
      omega
  have hrow : ∀ i, ∑ j, prodFrom M k (P * h) i j < 1 := by
    intro i
    obtain ⟨j, hj, hji⟩ := hC2 i
    have hex := ss32_walk a b j i hj hji
    have hle : Nat.find hex ≤ P :=
      hP.2 ⟨i, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩
    obtain ⟨m, c, hmz, h0, hm, hcm⟩ := Nat.find_spec hex
    have := hwalk m c h0 hcm m le_rfl
    rw [hm] at this
    exact ss32_persist M k hM hdiag _ _ (Nat.mul_le_mul_right h (by omega)) _ this
  have hnn := (ss32_inv M k hM (P * h)).1
  unfold normInf
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp [Real.iSup_of_isEmpty]
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ∑ j, |prodFrom M k (P * h) i j|)
    rw [← hi]
    simp only [abs_of_nonneg (hnn _ _)]
    exact hrow i

open Filter Topology

lemma ss33_sub {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (τ ψ : ℝ) (hτ : 0 < τ) (hψ : 0 < ψ) (s : Fin n → ℕ → ℕ)
    (dM : ℝ) (hdM : IsGreatest {x | ∃ i, x = ∑ j, |a i j| + |b i|} dM)
    (h37 : ψ < 1 / (τ * dM)) (t : ℕ) :
    (∀ i j, 0 ≤ Mmat a b τ ψ s t i j) ∧ ∀ i, ∑ j, Mmat a b τ ψ s t i j ≤ 1 := by
  classical
  have hc : 0 < τ * ψ := mul_pos hτ hψ
  have hdM' : ∀ i, ∑ j, |a i j| + |b i| ≤ dM := fun i => hdM.2 ⟨i, rfl⟩
  have hcd : τ * ψ * dM < 1 := by
    rcases le_or_gt dM 0 with hd | hd
    · have : 1 / (τ * dM) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonneg_of_nonpos hτ.le hd)
      linarith
    · rw [lt_div_iff₀ (mul_pos hτ hd)] at h37; linarith
  have hent := ss32_entry a b τ ψ s t hc dM hdM' hcd
  refine ⟨fun i j => le_trans (by positivity) (hent i j).1, fun i => ?_⟩
  rw [ss32_rowSum]
  have : 0 ≤ τ * ψ * (if active s i t then |b i| else 0) := by positivity
  linarith

lemma ss33_sign (r : ℝ) : |r| * Real.sign r = r := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · simp [Real.sign_of_neg hr, abs_of_neg hr]
  · simp [hr]
  · simp [Real.sign_of_pos hr, abs_of_pos hr]

open Classical in
lemma ss33_err {n p : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (τ ψ : ℝ) (s : Fin n → ℕ → ℕ)
    (V₁ : Set (Fin n)) (hC1 : StructBalanced a b V₁)
    (x0 : ℕ → EuclideanSpace ℝ (Fin p)) (x : Fin n → ℕ → EuclideanSpace ℝ (Fin p))
    (hrun : IsRun a b τ ψ s x0 x) (k : ℕ) (i : Fin n) :
    errVec V₁ x0 x i (k + 1) = ∑ j, Mmat a b τ ψ s k i j • errVec V₁ x0 x j k := by
  set σ : Fin n → ℝ := fun i => if i ∈ V₁ then 1 else -1 with hσ
  have he : ∀ j k, errVec V₁ x0 x j k = σ j • x j k - x0 k := by
    intro j k; simp only [errVec, σ]; split_ifs <;> simp
  have key : ∀ j, σ i * |a i j| * Real.sign (a i j) = |a i j| * σ j := by
    intro j
    have hs : |a i j| * Real.sign (a i j) = a i j := by
      exact ss33_sign _
    rw [mul_assoc, hs]
    obtain ⟨h1, h2⟩ := hC1.1 i j
    by_cases hi : i ∈ V₁ <;> by_cases hj : j ∈ V₁
    · simp [σ, hi, hj, abs_of_nonneg (h1 (by tauto))]
    · simp [σ, hi, hj, abs_of_nonpos (h2 (by tauto))]
    · simp [σ, hi, hj, abs_of_nonpos (h2 (by tauto))]
    · simp [σ, hi, hj, abs_of_nonneg (h1 (by tauto))]
  have keyb : σ i * |b i| * Real.sign (b i) = |b i| := by
    have hs : |b i| * Real.sign (b i) = b i := by
      exact ss33_sign _
    rw [mul_assoc, hs]
    by_cases hi : i ∈ V₁
    · simp [σ, hi, abs_of_nonneg ((hC1.2 i).1 hi)]
    · simp [σ, hi, abs_of_nonpos ((hC1.2 i).2 hi)]
  simp only [he, hrun.2 i k, hrun.1 k, ss32_Mmat_apply]
  by_cases hact : active s i k
  · simp only [protocol, if_pos hact]
    have hterm : ∀ j, σ i • (|a i j| • (Real.sign (a i j) • x j k - x i k)) =
        |a i j| • ((σ j • x j k - x0 k) - (σ i • x i k - x0 k)) := by
      intro j
      linear_combination (norm := module) (key j) • x j k
    have hb : σ i • (|b i| • (Real.sign (b i) • x0 k - x i k)) =
        |b i| • (-(σ i • x i k - x0 k)) := by
      linear_combination (norm := module) keyb • x0 k
    have hsum : σ i • ∑ j, |a i j| • (Real.sign (a i j) • x j k - x i k) =
        ∑ j, |a i j| • (σ j • x j k - x0 k) - (∑ j, |a i j|) • (σ i • x i k - x0 k) := by
      rw [Finset.smul_sum, Finset.sum_congr rfl (fun j _ => hterm j)]
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    have hrhs : ∑ j, ((if i = j then 1 - τ * ψ * ∑ l, |a i l| - τ * ψ * |b i| else 0) +
        τ * ψ * |a i j|) • (σ j • x j k - x0 k) =
        (1 - τ * ψ * ∑ l, |a i l| - τ * ψ * |b i|) • (σ i • x i k - x0 k) +
          (τ * ψ) • ∑ j, |a i j| • (σ j • x j k - x0 k) := by
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Finset.smul_sum, smul_smul]
    rw [hrhs]
    have hl : σ i • (x i k + τ • (ψ • ∑ j, |a i j| • (Real.sign (a i j) • x j k - x i k) +
        ψ • (|b i| • (Real.sign (b i) • x0 k - x i k)))) =
        σ i • x i k + (τ * ψ) • (σ i • ∑ j, |a i j| • (Real.sign (a i j) • x j k - x i k)) +
          (τ * ψ) • (σ i • (|b i| • (Real.sign (b i) • x0 k - x i k))) := by
      module
    rw [hl, hsum, hb]
    module
  · simp only [protocol, if_neg hact, smul_zero, add_zero]
    simp [ite_smul, Finset.sum_ite_eq]

lemma ss33_Mmat_congr {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (τ ψ : ℝ)
    (s : Fin n → ℕ → ℕ) (k k' : ℕ) (hkk : ∀ i, active s i k ↔ active s i k') :
    Mmat a b τ ψ s k = Mmat a b τ ψ s k' := by
  classical
  ext i j
  rw [ss32_Mmat_apply, ss32_Mmat_apply]
  by_cases h : active s i k
  · have h' := (hkk i).1 h; simp [h, h']
  · have h' : ¬ active s i k' := fun h' => h ((hkk i).2 h'); simp [h, h']

lemma ss33_prod {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : ℕ → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℕ → E)
    (hv : ∀ k i, v i (k + 1) = ∑ j, M k i j • v j k) (k : ℕ) :
    ∀ t i, v i (k + t) = ∑ j, prodFrom M k t i j • v j k := by
  intro t
  induction t with
  | zero => intro i; simp [prodFrom, Matrix.one_apply]
  | succ t ih =>
    intro i
    rw [← add_assoc, hv, ss32_prodFrom_succ]
    simp only [ih, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm

lemma ss33_bound {n : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → E) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ j, ‖v j‖ ≤ C) (i : Fin n) : ‖∑ j, Q i j • v j‖ ≤ normInf Q * C := by
  calc ‖∑ j, Q i j • v j‖ ≤ ∑ j, ‖Q i j • v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, |Q i j| * C := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ = (∑ j, |Q i j|) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ normInf Q * C :=
        mul_le_mul_of_nonneg_right
          (le_ciSup (f := fun i => ∑ j, |Q i j|) (Set.finite_range _).bddAbove i) hC

theorem solution {n p : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (τ ψ : ℝ) (hτ : 0 < τ) (hψ : 0 < ψ) (s : Fin n → ℕ → ℕ) (h : ℕ)
    (hs : IsAsyncInstants s h)
    (dM : ℝ) (hdM : IsGreatest {x | ∃ i, x = ∑ j, |a i j| + |b i|} dM)
    (h37 : ψ < 1 / (τ * dM))
    (V₁ : Set (Fin n)) (hC1 : StructBalanced a b V₁) (hC2 : LeaderReachable a b)
    (x0 : ℕ → EuclideanSpace ℝ (Fin p)) (x : Fin n → ℕ → EuclideanSpace ℝ (Fin p))
    (hrun : IsRun a b τ ψ s x0 x) :
    BipartiteTracking V₁ x0 x := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  have hex : ∀ i, ∃ z, reachWithin a b z i := fun i => by
    obtain ⟨j, hj, hji⟩ := hC2 i; exact ss32_walk a b j i hj hji
  let d : Fin n → ℕ := fun i => Nat.find (hex i)
  have hd : ∀ i, IsLeast {m | reachWithin a b m i} (d i) := fun i =>
    ⟨Nat.find_spec (hex i), fun m hm => Nat.find_min' (hex i) hm⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  have hP : IsGreatest {z | ∃ i, IsLeast {m | reachWithin a b m i} z} (d i0) := by
    refine ⟨⟨i0, hd i0⟩, ?_⟩
    rintro z ⟨i, hz⟩
    rw [hz.unique (hd i)]
    exact hi0 i (Finset.mem_univ _)
  have hlem := ss32_main a b τ ψ hτ hψ s h hs dM hdM h37 V₁ hC1 hC2 (d i0) hP
  set L := d i0 * h with hL
  set M := Mmat a b τ ψ s with hMdef
  -- the product over a window depends only on the finitely many activity patterns
  let pat : ℕ → (Fin L → Fin n → Bool) := fun k t i => decide (active s i (k + t))
  have hpat : ∀ k k', pat k = pat k' → prodFrom M k L = prodFrom M k' L := by
    intro k k' hkk
    unfold prodFrom
    congr 2
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    apply ss33_Mmat_congr
    intro i
    have := congrFun (congrFun hkk ⟨t, ht⟩) i
    simpa [pat] using this
  let G : (Fin L → Fin n → Bool) → ℝ := fun q =>
    if hq : ∃ k, pat k = q then normInf (prodFrom M hq.choose L) else 0
  have hG : ∀ k, normInf (prodFrom M k L) = G (pat k) := by
    intro k
    have hq : ∃ k', pat k' = pat k := ⟨k, rfl⟩
    simp only [G, dif_pos hq]
    rw [hpat _ _ hq.choose_spec]
  have hGlt : ∀ q, G q < 1 := fun q => by
    simp only [G]
    split_ifs with hq
    · exact hlem _
    · norm_num
  set ρ := max 0 (Finset.univ.sup' Finset.univ_nonempty G) with hρ
  have hρ1 : ρ < 1 :=
    max_lt zero_lt_one ((Finset.sup'_lt_iff _).2 (fun q _ => hGlt q))
  have hρ0 : 0 ≤ ρ := le_max_left _ _
  have hnorm : ∀ k, normInf (prodFrom M k L) ≤ ρ := fun k => by
    rw [hG]; exact le_trans (Finset.le_sup' G (Finset.mem_univ _)) (le_max_right _ _)
  -- the error system and its sup-norm
  set e := errVec V₁ x0 x with he
  have hstep : ∀ k i, e i (k + 1) = ∑ j, M k i j • e j k :=
    fun k i => ss33_err a b τ ψ s V₁ hC1 x0 x hrun k i
  let E : ℕ → ℝ := fun k => ⨆ i, ‖e i k‖
  have hE0 : ∀ k, 0 ≤ E k := fun k => Real.iSup_nonneg fun i => norm_nonneg _
  have hEle : ∀ k i, ‖e i k‖ ≤ E k := fun k i =>
    le_ciSup (f := fun i => ‖e i k‖) (Set.finite_range _).bddAbove i
  have hsub := ss33_sub a b τ ψ hτ hψ s dM hdM h37
  have hM1 : ∀ t, normInf (M t) ≤ 1 := fun t => by
    unfold normInf
    refine Real.iSup_le (fun i => ?_) zero_le_one
    rw [Finset.sum_congr rfl (fun j _ => abs_of_nonneg ((hsub t).1 i j))]
    exact (hsub t).2 i
  have hEmono : ∀ k, E (k + 1) ≤ E k := fun k => by
    refine Real.iSup_le (fun i => ?_) (hE0 k)
    rw [hstep]
    calc ‖∑ j, M k i j • e j k‖ ≤ normInf (M k) * E k := ss33_bound _ _ _ (hE0 k) (hEle k) i
      _ ≤ 1 * E k := mul_le_mul_of_nonneg_right (hM1 k) (hE0 k)
      _ = E k := one_mul _
  have hEL : ∀ k, E (k + L) ≤ ρ * E k := fun k => by
    refine Real.iSup_le (fun i => ?_) (mul_nonneg hρ0 (hE0 k))
    rw [ss33_prod M e hstep k L i]
    calc ‖∑ j, prodFrom M k L i j • e j k‖ ≤ normInf (prodFrom M k L) * E k :=
          ss33_bound _ _ _ (hE0 k) (hEle k) i
      _ ≤ ρ * E k := mul_le_mul_of_nonneg_right (hnorm k) (hE0 k)
  have hEm : ∀ m, E (m * L) ≤ ρ ^ m * E 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, pow_succ]
      calc E (m * L + L) ≤ ρ * E (m * L) := hEL _
        _ ≤ ρ * (ρ ^ m * E 0) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ m * ρ * E 0 := by ring
  have hanti : Antitone E := antitone_nat_of_succ_le hEmono
  have hlim : Tendsto E atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht : Tendsto (fun m => ρ ^ m * E 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (E 0)
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨m * L, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hE0 k)]
    exact lt_of_le_of_lt (le_trans (hanti hk) (hEm m)) hm
  have hei : ∀ i, Tendsto (fun k => ‖e i k‖) atTop (𝓝 0) := fun i =>
    squeeze_zero (fun k => norm_nonneg _) (fun k => hEle k i) hlim
  refine ⟨fun i hi => (hei i).congr (fun k => ?_), fun i hi => (hei i).congr (fun k => ?_)⟩
  · simp [e, errVec, hi]
  · simp only [e, errVec, if_neg hi]
    rw [← norm_neg]; congr 1; abel
