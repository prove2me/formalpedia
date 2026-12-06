-- Prove2me | solution 1 for SubSuperStoch.AsyncTrack.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:07:13.181721+00:00
-- url     : https://prove2.me/submissions/4e933a78-2716-481a-a631-bbc175b81117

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

theorem solution {n : ℕ} (a : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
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
