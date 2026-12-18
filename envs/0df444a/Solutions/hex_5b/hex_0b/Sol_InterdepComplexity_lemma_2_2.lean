-- Prove2me | solution 1 for InterdepComplexity.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:24:30.715597+00:00
-- url     : https://prove2.me/submissions/028a201e-69e4-4fea-9474-447e5d7d7a02

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_1f.hex_a5.Def_InterdepComplexity_Truthfulness

set_option autoImplicit false

namespace InterdepComplexity.L22
open Finset

/-! ### Single-parameter core: Myerson payments on a finite type set -/

section core
variable {T : Type} [Fintype T] (w a : T → ℝ)

/-- `Â(z) = max {a(b) : w(b) < z}` (and `0` if there is none) -/
noncomputable def Ahat (z : ℝ) : ℝ := ⨆ b, if w b < z then a b else 0

/-- the utility `U(t) = ∫_{z₀}^{w(t)} Â` -/
noncomputable def Uf (z0 : ℝ) (t : T) : ℝ := ∫ z in z0..w t, Ahat w a z

variable (ha0 : ∀ t, 0 ≤ a t) (hmono : ∀ t t', w t < w t' → a t ≤ a t')

include ha0 in
theorem Ahat_nonneg (z : ℝ) : 0 ≤ Ahat w a z := by
  unfold Ahat
  apply Real.iSup_nonneg
  intro b; split_ifs
  · exact ha0 b
  · exact le_rfl

include ha0 in
theorem Ahat_mono : Monotone (Ahat w a) := by
  intro z z' h
  unfold Ahat
  apply ciSup_mono (Set.finite_range _).bddAbove
  intro b
  by_cases h1 : w b < z
  · have h2 : w b < z' := lt_of_lt_of_le h1 h
    simp [h1, h2]
  · simp only [h1, if_false]
    split_ifs
    · exact ha0 b
    · exact le_rfl

theorem Ahat_ge (b : T) (z : ℝ) (h : w b < z) : a b ≤ Ahat w a z := by
  unfold Ahat
  exact le_ciSup_of_le (Set.finite_range _).bddAbove b (by simp [h])

include ha0 hmono in
theorem Ahat_le (b : T) (z : ℝ) (h : z ≤ w b) : Ahat w a z ≤ a b := by
  have : Nonempty T := ⟨b⟩
  unfold Ahat
  apply ciSup_le
  intro b'
  split_ifs with h'
  · exact hmono b' b (lt_of_lt_of_le h' h)
  · exact ha0 b

include ha0 in
theorem II (x y : ℝ) : IntervalIntegrable (Ahat w a) MeasureTheory.volume x y :=
  (Ahat_mono w a ha0).intervalIntegrable

include ha0 hmono in
theorem Uf_ic (z0 : ℝ) (t b : T) : Uf w a z0 b + a b * (w t - w b) ≤ Uf w a z0 t := by
  unfold Uf
  rw [← intervalIntegral.integral_add_adjacent_intervals (II w a ha0 z0 (w b)) (II w a ha0 (w b) (w t))]
  suffices a b * (w t - w b) ≤ ∫ z in w b..w t, Ahat w a z by linarith
  rcases le_total (w b) (w t) with h | h
  · have := intervalIntegral.integral_mono_on_of_le_Ioo h intervalIntegrable_const
      (II w a ha0 _ _) (fun x hx => Ahat_ge w a b x hx.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on h (II w a ha0 _ _) intervalIntegrable_const
      (fun x hx => Ahat_le w a ha0 hmono b x hx.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [intervalIntegral.integral_symm]
    linarith

include ha0 in
theorem Uf_nonneg (z0 : ℝ) (t : T) (hz : z0 ≤ w t) : 0 ≤ Uf w a z0 t :=
  intervalIntegral.integral_nonneg hz (fun u _ => Ahat_nonneg w a ha0 u)

include ha0 hmono in
theorem Uf_le (z0 : ℝ) (t : T) (hz : z0 ≤ w t) : Uf w a z0 t ≤ a t * (w t - z0) := by
  have := intervalIntegral.integral_mono_on hz (II w a ha0 _ _) intervalIntegrable_const
    (fun x hx => Ahat_le w a ha0 hmono t x hx.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at this
  unfold Uf; linarith

end core

/-! ### Profiles -/

variable {n k : ℕ}

theorem join_others (i : Fin n) (t : Fin k) (s : Profile n k) :
    join i t (others s i) = Function.update s i t := by
  funext j; unfold join others; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem join_upd (i : Fin n) (t t' : Fin k) (r : Others n k i) :
    join i t r = Function.update (join i t' r) i t := by
  funext j; unfold join; by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- the slice of a table at agent `i` through the profile `s` -/
def sl (f : Fin n → Profile n k → ℝ) (i : Fin n) (s : Profile n k) : Fin k → ℝ :=
  fun b => f i (Function.update s i b)

theorem sl_upd (f : Fin n → Profile n k → ℝ) (i : Fin n) (s : Profile n k) (b : Fin k) :
    sl f i (Function.update s i b) = sl f i s := by
  funext b'; simp [sl]

theorem sl_self (f : Fin n → Profile n k → ℝ) (i : Fin n) (s : Profile n k) :
    sl f i s (s i) = f i s := by
  simp [sl]

theorem sl_neg (f : Fin n → Profile n k → ℝ) (i : Fin n) (s : Profile n k) :
    sl (fun j s => - f j s) i s = fun b => - sl f i s b := rfl

/-! ### Goods -/

/-- Myerson payments for a good -/
noncomputable def payG (v x : Fin n → Profile n k → ℝ) : Fin n → Profile n k → ℝ :=
  fun i s => x i s * v i s - Uf (sl v i s) (sl x i s) 0 (s i)

theorem good_mono (v : Fin n → Profile n k → ℝ) (x : AllocRule n k) (hx : IsAllocRule x)
    (hv : ∀ i s, 0 < v i s) (hm : IsMonotoneFor (valueOrders v) x) :
    IsTruthfulGood v x (payG v x) := by
  have ha0 : ∀ i s b, 0 ≤ sl x i s b := fun i s b => (hx.1 _ _).1
  have hmn : ∀ i s t t', sl v i s t < sl v i s t' → sl x i s t ≤ sl x i s t' := by
    intro i s t t' h
    have := hm i (others s i) t t'
    simp only [valueOrders, join_others] at this
    exact this h
  have hz : ∀ i s b, (0 : ℝ) ≤ sl v i s b := fun i s b => (hv _ _).le
  refine ⟨fun i s => ?_, fun s i bi => ?_, fun s i => ?_⟩
  · unfold payG
    have := Uf_le (sl v i s) (sl x i s) (ha0 i s) (hmn i s) 0 (s i) (hz i s _)
    rw [sl_self, sl_self] at this
    linarith
  · unfold utilGood payG
    simp only [sl_upd, Function.update_self]
    have := Uf_ic (sl v i s) (sl x i s) (ha0 i s) (hmn i s) 0 (s i) bi
    rw [sl_self] at this
    have e1 : x i (Function.update s i bi) = sl x i s bi := rfl
    have e2 : v i (Function.update s i bi) = sl v i s bi := rfl
    rw [e1, e2]
    linarith
  · unfold utilGood payG
    have := Uf_nonneg (sl v i s) (sl x i s) (ha0 i s) 0 (s i) (hz i s _)
    linarith

theorem mono_of_good (v : Fin n → Profile n k → ℝ) (x : AllocRule n k) (p : Fin n → Profile n k → ℝ)
    (hp : IsTruthfulGood v x p) : IsMonotoneFor (valueOrders v) x := by
  intro i r t t' h
  unfold valueOrders at h
  have h1 := hp.2.1 (join i t r) i t'
  have h2 := hp.2.1 (join i t' r) i t
  rw [← join_upd i t' t r] at h1
  rw [← join_upd i t t' r] at h2
  unfold utilGood at h1 h2
  nlinarith

/-! ### Chores -/

/-- the anchor `C = ∑ c ≥ max c` -/
noncomputable def Ctot (c : Fin n → Profile n k → ℝ) : ℝ := ∑ i, ∑ s, c i s

theorem le_Ctot (c : Fin n → Profile n k → ℝ) (hc : ∀ i s, 0 < c i s) (i : Fin n) (s : Profile n k) :
    c i s ≤ Ctot c := by
  unfold Ctot
  calc c i s ≤ ∑ s', c i s' :=
        Finset.single_le_sum (f := fun s' => c i s') (fun s' _ => (hc i s').le) (Finset.mem_univ s)
    _ ≤ ∑ j, ∑ s', c j s' :=
        Finset.single_le_sum (f := fun j => ∑ s', c j s')
          (fun j _ => Finset.sum_nonneg fun s' _ => (hc j s').le) (Finset.mem_univ i)

/-- Myerson payments for a chore -/
noncomputable def payC (c x : Fin n → Profile n k → ℝ) : Fin n → Profile n k → ℝ :=
  fun i s => x i s * c i s + Uf (fun b => - sl c i s b) (sl x i s) (- Ctot c) (s i)

theorem chore_mono (c : Fin n → Profile n k → ℝ) (x : AllocRule n k) (hx : IsAllocRule x)
    (hc : ∀ i s, 0 < c i s) (hm : IsMonotoneFor (costOrders c) x) :
    IsTruthfulChore c x (payC c x) := by
  have ha0 : ∀ i s b, 0 ≤ sl x i s b := fun i s b => (hx.1 _ _).1
  have hmn : ∀ i s t t', - sl c i s t < - sl c i s t' → sl x i s t ≤ sl x i s t' := by
    intro i s t t' h
    have := hm i (others s i) t t'
    simp only [costOrders, join_others] at this
    exact this (by simp only [sl] at h; linarith)
  have hz : ∀ i s b, - Ctot c ≤ - sl c i s b := fun i s b => by
    simp only [sl]; linarith [le_Ctot c hc i (Function.update s i b)]
  refine ⟨fun i s => ?_, fun s i bi => ?_, fun s i => ?_⟩
  · unfold payC
    have := Uf_nonneg (fun b => - sl c i s b) (sl x i s) (ha0 i s) (- Ctot c) (s i) (hz i s _)
    have h1 := (hx.1 i s).1
    have h2 := (hc i s).le
    have : 0 ≤ x i s * c i s := mul_nonneg h1 h2
    linarith
  · unfold utilChore payC
    simp only [sl_upd, Function.update_self]
    have := Uf_ic (fun b => - sl c i s b) (sl x i s) (ha0 i s) (hmn i s) (- Ctot c) (s i) bi
    simp only [sl_self] at this
    have e1 : x i (Function.update s i bi) = sl x i s bi := rfl
    have e2 : c i (Function.update s i bi) = sl c i s bi := rfl
    rw [e1, e2]
    linarith
  · unfold utilChore payC
    have := Uf_nonneg (fun b => - sl c i s b) (sl x i s) (ha0 i s) (- Ctot c) (s i) (hz i s _)
    linarith

theorem mono_of_chore (c : Fin n → Profile n k → ℝ) (x : AllocRule n k) (p : Fin n → Profile n k → ℝ)
    (hp : IsTruthfulChore c x p) : IsMonotoneFor (costOrders c) x := by
  intro i r t t' h
  unfold costOrders at h
  have h1 := hp.2.1 (join i t r) i t'
  have h2 := hp.2.1 (join i t' r) i t
  rw [← join_upd i t' t r] at h1
  rw [← join_upd i t t' r] at h2
  unfold utilChore at h1 h2
  nlinarith

end InterdepComplexity.L22

open InterdepComplexity InterdepComplexity.L22 in
theorem solution {n k : ℕ} (x : AllocRule n k) (hx : IsAllocRule x) :
    (∀ v : Fin n → Profile n k → ℝ, (∀ i s, 0 < v i s) →
      (ImplementableGood v x ↔ IsMonotoneFor (valueOrders v) x)) ∧
    (∀ c : Fin n → Profile n k → ℝ, (∀ i s, 0 < c i s) →
      (ImplementableChore c x ↔ IsMonotoneFor (costOrders c) x)) := by
  refine ⟨fun v hv => ⟨fun ⟨p, hp⟩ => mono_of_good v x p hp,
    fun hm => ⟨_, good_mono v x hx hv hm⟩⟩, fun c hc => ⟨fun ⟨p, hp⟩ => mono_of_chore c x p hp,
    fun hm => ⟨_, chore_mono c x hx hc hm⟩⟩⟩
