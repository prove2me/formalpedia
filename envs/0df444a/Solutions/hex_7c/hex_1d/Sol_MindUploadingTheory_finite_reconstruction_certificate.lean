-- Prove2me | solution 1 for MindUploadingTheory.finite_reconstruction_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T06:08:10.833769+00:00
-- url     : https://prove2.me/submissions/298c4abe-1807-4178-a010-6fa430a6fcac

import Definitions.hex_3e.hex_b9.Def_MUT_HistoryLaws
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MindUploadingTheory
open scoped BigOperators

private theorem sum_snoc {X : Type} [Fintype X] {T : ℕ} (f : (Fin (T+1) → X) → ℝ) :
    (∑ s, f s) = ∑ p : Fin T → X, ∑ x : X, f (Fin.snoc p x) := by
  classical
  calc
    _ = ∑ v : X × (Fin T → X), f (Fin.snoc v.2 v.1) :=
      (Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (T+1) => X))
        (fun v => f (Fin.snoc v.2 v.1)) f (fun _ => rfl)).symm
    _ = ∑ x : X, ∑ p : Fin T → X, f (Fin.snoc p x) := Fintype.sum_prod_type _
    _ = _ := Finset.sum_comm

private theorem ofFn_snoc {X : Type} {T : ℕ} (p : Fin T → X) (x : X) :
    List.ofFn (Fin.snoc p x) = List.ofFn p ++ [x] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem history_snoc {X : Type} (μ : X → ℝ) (P : List X → X → ℝ)
    (T : ℕ) (p : Fin (T+1) → X) (x : X) :
    finiteHistoryPath μ P (T+1) (Fin.snoc p x) =
      finiteHistoryPath μ P T p * P (List.ofFn p) x := by
  unfold finiteHistoryPath
  rw [Fin.prod_univ_castSucc, Fin.snoc_apply_zero, mul_assoc]
  have hlast : (Fin.last T).succ = Fin.last (T+1) := by ext; rfl
  have ht : (List.ofFn (Fin.snoc p x)).take ((Fin.last T).val + 1) = List.ofFn p := by
    rw [ofFn_snoc, List.take_append_of_le_length (by simp)]
    simp
  have he (t : Fin T) : (List.ofFn (Fin.snoc p x)).take (t.castSucc.val + 1) =
      (List.ofFn p).take (t.val + 1) := by
    rw [ofFn_snoc, List.take_append_of_le_length (by simp only [List.length_ofFn]; omega)]
    rfl
  rw [ht, hlast, Fin.snoc_last]
  congr 2
  apply Finset.prod_congr rfl
  intro t _
  simp only [he, ← Fin.castSucc_succ, Fin.snoc_castSucc]

private theorem history_law {X : Type} [Fintype X] (μ : X → ℝ)
    (P : List X → X → ℝ) (hμ : IsFiniteLaw μ) (hP : ∀ s, IsFiniteLaw (P s)) (T : ℕ) :
    IsFiniteLaw (finiteHistoryPath μ P T) := by
  constructor
  · intro s
    unfold finiteHistoryPath
    exact mul_nonneg (hμ.1 _) (Finset.prod_nonneg fun t _ => (hP _).1 _)
  · induction T with
    | zero =>
      rw [sum_snoc]
      have h0 (s : Fin 0 → X) (x : X) : Fin.snoc (α := fun _ => X) s x (0 : Fin 1) = x :=
        by rw [Fin.snoc_zero]
      simp [finiteHistoryPath, h0, hμ.2]
    | succ T ih =>
      rw [sum_snoc]
      simp_rw [history_snoc, ← Finset.mul_sum, fun p : Fin (T+1) → X => (hP (List.ofFn p)).2, mul_one]
      exact ih

private theorem tv_overlap {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q) :
    finiteTV p q = 1 - ∑ x, min (p x) (q x) := by
  have hab (x : X) : |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
    rcases le_total (p x) (q x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  unfold finiteTV
  simp_rw [hab, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hp.2, hq.2]
  ring

private theorem history_overlap {X : Type} [Fintype X] (μ ν : X → ℝ)
    (P Q : List X → X → ℝ) (hμ : IsFiniteLaw μ) (hν : IsFiniteLaw ν)
    (hP : ∀ h, IsFiniteLaw (P h)) (hQ : ∀ h, IsFiniteLaw (Q h))
    (δ₀ δ : ℝ) (hδ : δ ≤ 1) (hbase : finiteTV μ ν ≤ δ₀)
    (hstep : ∀ h, finiteTV (P h) (Q h) ≤ δ) (T : ℕ) :
    (1-δ₀)*(1-δ)^T ≤ ∑ p, min (finiteHistoryPath μ P T p) (finiteHistoryPath ν Q T p) := by
  classical
  have hlocal (h : List X) : 1 - δ ≤ ∑ x, min (P h x) (Q h x) := by
    have he := hstep h
    rw [tv_overlap _ _ (hP h) (hQ h)] at he
    linarith
  induction T with
  | zero =>
    rw [pow_zero, mul_one, sum_snoc]
    have hh (s : Fin 0 → X) (x : X) : Fin.snoc (α := fun _ => X) s x (0 : Fin 1) = x :=
        by rw [Fin.snoc_zero]
    simp only [finiteHistoryPath, hh, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
    rw [tv_overlap μ ν hμ hν] at hbase
    linarith
  | succ T ih =>
    let m (s : Fin (T+1) → X) := min (finiteHistoryPath μ P T s) (finiteHistoryPath ν Q T s)
    have hm (s) : 0 ≤ m s :=
      le_min ((history_law μ P hμ hP T).1 s) ((history_law ν Q hν hQ T).1 s)
    calc
      _ = ((1-δ₀)*(1-δ)^T)*(1-δ) := by rw [pow_succ, mul_assoc]
      _ ≤ (∑ s, m s)*(1-δ) := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ)
      _ = ∑ s, m s*(1-δ) := Finset.sum_mul ..
      _ ≤ ∑ s, m s*(∑ x, min (P (List.ofFn s) x) (Q (List.ofFn s) x)) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hlocal (List.ofFn s)) (hm s)
      _ = ∑ s : Fin (T+1) → X, ∑ x, m s * min (P (List.ofFn s) x) (Q (List.ofFn s) x) := by
        simp_rw [Finset.mul_sum]
      _ ≤ _ := by
        rw [sum_snoc (T := T+1)]
        simp_rw [history_snoc]
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro x _
        apply le_min
        · exact mul_le_mul (min_le_left _ _) (min_le_left _ _)
            (le_min ((hP _).1 _) ((hQ _).1 _)) ((history_law μ P hμ hP T).1 _)
        · exact mul_le_mul (min_le_right _ _) (min_le_right _ _)
            (le_min ((hP _).1 _) ((hQ _).1 _)) ((history_law ν Q hν hQ T).1 _)

private theorem push_tv {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (o : X → Y) (p q : X → ℝ) :
    finiteTV (fun y => ∑ x, if o x = y then p x else 0)
      (fun y => ∑ x, if o x = y then q x else 0) ≤ finiteTV p q := by
  unfold finiteTV
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hd (y : Y) :
      (∑ x, if o x = y then p x else 0) - (∑ x, if o x = y then q x else 0) =
      ∑ x, if o x = y then p x - q x else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : o x = y <;> simp [h]
  simp_rw [hd]
  calc
    _ ≤ ∑ y, ∑ x, |if o x = y then p x - q x else 0| :=
      Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x, |p x - q x| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (o x)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · simp

private theorem product_error_linear (δ₀ δ : ℝ) (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (T : ℕ) :
    1 - (1 - δ₀) * (1 - δ)^T ≤ δ₀ + T * δ := by
  have hPow (T : ℕ) : (1 - δ)^T ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hδ.2) (by linarith [hδ.1])
  induction T with
  | zero => simp
  | succ T ih =>
    have he : (1-δ₀)*(1-δ)^T ≤ 1 := by
      calc
        _ ≤ (1-δ₀)*1 := mul_le_mul_of_nonneg_left (hPow T) (sub_nonneg.mpr hδ₀.2)
        _ ≤ 1 := by linarith [hδ₀.1]
    have hm := mul_le_mul_of_nonneg_right he hδ.1
    rw [pow_succ, Nat.cast_succ]
    nlinarith only [ih, hm]

private theorem history_tv_cert
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (μ ν : X → ℝ) (P Q : List X → X → ℝ) (o : X → Y)
    (δ₀ δ : ℝ) (T : ℕ)
    (hμ : IsFiniteLaw μ) (hν : IsFiniteLaw ν)
    (hP : ∀ h, IsFiniteLaw (P h)) (hQ : ∀ h, IsFiniteLaw (Q h))
    (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hinit : finiteTV μ ν ≤ δ₀)
    (hlocal : ∀ h, finiteTV (P h) (Q h) ≤ δ) :
    finiteTV (finiteObservedPath μ P o T) (finiteObservedPath ν Q o T)
      ≤ 1 - (1 - δ₀) * (1 - δ) ^ T ∧
    1 - (1 - δ₀) * (1 - δ) ^ T ≤ δ₀ + T * δ := by
  refine ⟨?_, product_error_linear δ₀ δ hδ₀ hδ T⟩
  have hh := history_overlap μ ν P Q hμ hν hP hQ δ₀ δ hδ.2 hinit hlocal T
  calc
    _ ≤ finiteTV (finiteHistoryPath μ P T) (finiteHistoryPath ν Q T) :=
      push_tv (fun s i => o (s i)) _ _
    _ = 1 - ∑ s, min (finiteHistoryPath μ P T s) (finiteHistoryPath ν Q T s) :=
      tv_overlap _ _ (history_law μ P hμ hP T) (history_law ν Q hν hQ T)
    _ ≤ _ := sub_le_sub_left hh 1

private theorem tv_triangle {X : Type} [Fintype X] (p q r : X → ℝ) :
    finiteTV p r ≤ finiteTV p q + finiteTV q r := by
  unfold finiteTV
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  calc
    _ = |(p x - q x) + (q x - r x)| := by rw [show (p x-q x)+(q x-r x)=p x-r x by ring]
    _ ≤ _ := abs_add_le _ _

private theorem tv_bounded {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : IsFiniteLaw p) (hq : IsFiniteLaw q) : finiteTV p q ≤ 1 := by
  rw [tv_overlap p q hp hq]
  exact sub_le_self _ (Finset.sum_nonneg fun x _ => le_min (hp.1 x) (hq.1 x))

private theorem mixture_law' {X R : Type} [Fintype X] [Fintype R]
    (ρ : R → ℝ) (u : R → X → ℝ) (hρ : IsFiniteLaw ρ) (hu : ∀ r, IsFiniteLaw (u r)) :
    IsFiniteLaw (finiteMixture ρ u) := by
  constructor
  · intro x
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hρ.1 r) ((hu r).1 x)
  · unfold finiteMixture
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun r => (hu r).2, mul_one]
    exact hρ.2

private theorem tv_mixture' {X R : Type} [Fintype X] [Fintype R] (p : X → ℝ)
    (ρ : R → ℝ) (u : R → X → ℝ) (hρ : IsFiniteLaw ρ) :
    finiteTV p (finiteMixture ρ u) ≤ ∑ r, ρ r * finiteTV p (u r) := by
  have h (x : X) : p x - finiteMixture ρ u x = ∑ r, ρ r * (p x - u r x) := by
    unfold finiteMixture
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hρ.2, one_mul]
  unfold finiteTV
  simp_rw [h]
  calc
    _ ≤ (∑ x, ∑ r, |ρ r * (p x - u r x)|) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        (by norm_num)
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [abs_mul, fun r => abs_of_nonneg (hρ.1 r), ← Finset.mul_sum, div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring

theorem solution
    {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R]
    [DecidableEq Y] [DecidableEq R]
    (μ : X → ℝ) (ν : R → X → ℝ)
    (P : List X → X → ℝ) (Q : R → List X → X → ℝ) (o : X → Y)
    (T : ℕ) (bio : (Fin (T + 1) → Y) → ℝ)
    (u : R → (Fin (T + 1) → Y) → ℝ)
    (ρ : R → ℝ) (good : Finset R) (α εabs δ₀ δ εio : ℝ)
    (hμ : IsFiniteLaw μ) (hP : ∀ h, IsFiniteLaw (P h))
    (hbio : IsFiniteLaw bio) (hu : ∀ r, IsFiniteLaw (u r))
    (hρ : IsFiniteLaw ρ) (hα : 0 ≤ α ∧ α ≤ 1)
    (habs : 0 ≤ εabs) (hio : 0 ≤ εio)
    (hδ₀ : 0 ≤ δ₀ ∧ δ₀ ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (hgood : 1 - α ≤ ∑ r ∈ good, ρ r)
    (habstract : finiteTV bio (finiteObservedPath μ P o T) ≤ εabs)
    (hν : ∀ r ∈ good, IsFiniteLaw (ν r))
    (hQ : ∀ r ∈ good, ∀ h, IsFiniteLaw (Q r h))
    (hinit : ∀ r ∈ good, finiteTV μ (ν r) ≤ δ₀)
    (hlocal : ∀ r ∈ good, ∀ h, finiteTV (P h) (Q r h) ≤ δ)
    (hinterface : ∀ r ∈ good,
      finiteTV (finiteObservedPath (ν r) (Q r) o T) (u r) ≤ εio) :
    let B := εabs + δ₀ + T * δ + εio
    (∀ r ∈ good, finiteTV bio (u r) ≤ min 1 B) ∧
    finiteTV bio (finiteMixture ρ u) ≤ min 1 (B + α) ∧
    (∑ r, if min 1 B < finiteTV bio (u r) then ρ r else 0) ≤ α := by
  dsimp only
  let B := εabs + δ₀ + T * δ + εio
  have hB : 0 ≤ B := by
    have h : 0 ≤ (T : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.1
    dsimp [B]
    linarith [hδ₀.1]
  let O := finiteObservedPath μ P o T
  have hGood (r : R) (hr : r ∈ good) : finiteTV bio (u r) ≤ min 1 B := by
    have ht := history_tv_cert μ (ν r) P (Q r) o δ₀ δ T hμ (hν r hr) hP (hQ r hr)
      hδ₀ hδ (hinit r hr) (hlocal r hr)
    let M := finiteObservedPath (ν r) (Q r) o T
    apply le_min (tv_bounded bio _ hbio (hu r))
    calc
      _ ≤ finiteTV bio O + finiteTV O (u r) := tv_triangle _ _ _
      _ ≤ εabs + (finiteTV O M + finiteTV M (u r)) :=
        add_le_add habstract (tv_triangle _ _ _)
      _ ≤ B := by
        dsimp [B]
        linarith [(ht.1.trans ht.2), hinterface r hr]
  let bad := Finset.univ \ good
  have hsρ : (∑ r ∈ bad, ρ r) + (∑ r ∈ good, ρ r) = 1 := by
    rw [Finset.sum_sdiff (f := ρ) (Finset.subset_univ good), hρ.2]
  have hbad : ∑ r ∈ bad, ρ r ≤ α := by linarith
  have hgs : ∑ r ∈ good, ρ r ≤ 1 := by
    have hh : 0 ≤ ∑ r ∈ bad, ρ r := Finset.sum_nonneg fun r _ => hρ.1 r
    linarith
  have hM : finiteTV bio (finiteMixture ρ u) ≤ B + α := by
    have hsum := Finset.sum_sdiff (f := fun r => ρ r * finiteTV bio (u r))
      (Finset.subset_univ good)
    refine (tv_mixture' bio ρ u hρ).trans ?_
    rw [← hsum]
    have hG : ∑ r ∈ good, ρ r * finiteTV bio (u r) ≤ B := by
      calc
        _ ≤ ∑ r ∈ good, ρ r * B :=
          Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left ((hGood r hr).trans (min_le_right _ _)) (hρ.1 r)
        _ = (∑ r ∈ good, ρ r) * B := (Finset.sum_mul ..).symm
        _ ≤ B := by simpa using mul_le_mul_of_nonneg_right hgs hB
    have hD : ∑ r ∈ bad, ρ r * finiteTV bio (u r) ≤ α := by
      calc
        _ ≤ ∑ r ∈ bad, ρ r := Finset.sum_le_sum fun r _ => by
          simpa using mul_le_mul_of_nonneg_left (tv_bounded bio _ hbio (hu r)) (hρ.1 r)
        _ ≤ _ := hbad
    linarith
  refine ⟨hGood, le_min (tv_bounded bio _ hbio (mixture_law' ρ u hρ hu)) hM, ?_⟩
  change (∑ r, if min 1 B < finiteTV bio (u r) then ρ r else 0) ≤ α
  have hsum := Finset.sum_sdiff (f := fun r => if min 1 B < finiteTV bio (u r) then ρ r else 0)
      (Finset.subset_univ good)
  rw [← hsum]
  have hz : (∑ r ∈ good, if min 1 B < finiteTV bio (u r) then ρ r else 0) = 0 := by
    exact Finset.sum_eq_zero fun r hr => if_neg (not_lt_of_ge (hGood r hr))
  rw [hz, add_zero]
  exact (Finset.sum_le_sum fun r _ => by split <;> simp [hρ.1 r]).trans hbad
