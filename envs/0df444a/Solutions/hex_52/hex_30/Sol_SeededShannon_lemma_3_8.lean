-- Prove2me | solution 1 for SeededShannon.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T22:33:07.327396+00:00
-- url     : https://prove2.me/submissions/8ceb7442-4471-4825-8d30-83c31ce4bc06

import Mathlib
import Definitions.hex_7a.hex_0b.Def_SeededShannon_overlapFail

set_option autoImplicit false
open SeededShannon
open NoisyOWMPC Filter
namespace PRCOverlap
open Classical
set_option maxHeartbeats 700000
variable {A W : Type} [Fintype A] [Nonempty A] [Fintype W]
lemma pos (p : A → Prop) : 0 ≤ wprob (unifW A) p := by
  unfold wprob unifW
  exact Finset.sum_nonneg fun _ _ => by split <;> positivity
lemma union {Ω : Type} [Fintype Ω] {B : Type} (s : Finset B)
    (E : Ω → Prop) (F : B → Ω → Prop) (h : ∀ x, E x → ∃ i ∈ s, F i x) :
    wprob (unifW Ω) E ≤ ∑ i ∈ s, wprob (unifW Ω) (F i) := by
  unfold wprob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have u : 0 ≤ unifW Ω x := by unfold unifW; positivity
  have g (i : B) (_ : i ∈ s) : 0 ≤ if F i x then unifW Ω x else 0 := by split <;> simp [u]
  split
  · rename_i e
    obtain ⟨i,hi,he⟩ := h x e
    exact (if_pos he : (if F i x then unifW Ω x else 0) = _).symm.le.trans
      (Finset.single_le_sum g hi)
  · exact Finset.sum_nonneg g
lemma allKeys {q : ℕ} (s : Finset (Fin q)) (p : A → Prop) :
    wprob (unifW (Fin q → A)) (fun x => ∀ i ∈ s, p (x i)) =
    (wprob (unifW A) p) ^ s.card := by
  let f := fun (i : Fin q) (a : A) => if i ∈ s ∧ ¬ p a then (0:ℝ) else unifW A a
  have h (i : Fin q) : ∑ a, f i a = if i ∈ s then wprob (unifW A) p else 1 := by
    by_cases hi : i ∈ s
    · simp [f,hi,wprob,ite_not]
    · have ha : (Fintype.card A : ℝ) ≠ 0 := by positivity
      simp [f,hi,unifW,nsmul_eq_mul,ha]
  have g (x : Fin q → A) : ∏ i, f i (x i) = if ∀ i ∈ s, p (x i) then unifW _ x else 0 := by
    split
    · rename_i e
      have k (i : Fin q) : f i (x i) = unifW A (x i) := if_neg fun hn => hn.2 (e _ hn.1)
      simp [k,unifW,Fintype.card_fun]
    · rename_i e
      push Not at e
      obtain ⟨i,hi,hx⟩ := e
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_pos ⟨hi,hx⟩)
  have a := Fintype.prod_sum (κ := fun _ : Fin q => A) f
  simp only [h,g] at a
  rw [Finset.prod_ite_mem _ s (fun _ => wprob (unifW A) p),Finset.univ_inter,Finset.prod_const] at a
  rw [a,wprob]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i ∈ s, p (x i) <;> simp [h]
lemma counting (q l : ℕ) (p : W → A → Prop) [∀ w a, Decidable (p w a)] (r : ℝ)
    (hp : ∀ w, wprob (unifW A) (p w) ≤ r) :
    wprob (unifW (Fin q → A)) (fun x => ∃ w, l <
      (Finset.univ.filter (fun j => p w (x j))).card) ≤
    Fintype.card W * ((q:ℝ) * r) ^ (l+1) := by
  let f := fun (w : W) (x : Fin q → A) => l < (Finset.univ.filter (fun j => p w (x j))).card
  refine (union Finset.univ _ f (by rintro x ⟨w,h⟩; exact ⟨w,Finset.mem_univ _,h⟩)).trans ?_
  rw [← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro w _
  let S := Finset.univ.powersetCard (l+1) (α := Fin q)
  let F := fun (s : Finset (Fin q)) (x : Fin q → A) => ∀ i ∈ s, p w (x i)
  have h (x : Fin q → A) (hx : f w x) : ∃ s ∈ S, F s x := by
    obtain ⟨s,hs,he⟩ := Finset.exists_subset_card_eq (show l+1 ≤
      (Finset.univ.filter (fun j => p w (x j))).card from hx)
    exact ⟨s,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,he⟩,
      fun i hi => (Finset.mem_filter.mp (hs hi)).2⟩
  refine (union S _ F h).trans ?_
  calc
    _ ≤ ∑ _s ∈ S, r ^ (l+1) := by
      apply Finset.sum_le_sum
      intro s hs
      unfold F
      rw [allKeys,(Finset.mem_powersetCard.mp hs).2]
      exact pow_le_pow_left₀ (pos _) (hp w) _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ((pos _).trans (hp w)) _)
      simp only [S,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
      exact_mod_cast Nat.choose_le_pow q (l+1)
lemma estimate {x : ℝ} {n m l : ℕ} (hx : 0 ≤ x) (hu : x ≤ 1/2)
    (h : ((n:ℝ)+m) / Real.logb 2 (1/x) ≤ l) :
    (2:ℝ)^n * x^(l+1) ≤ (2:ℝ)^(-(m:ℝ)) := by
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0,zero_pow (by omega : l+1 ≠ 0),mul_zero]; positivity
  have a : 1 < 1/x := (lt_div_iff₀ h0).mpr (by linarith)
  have b := (div_le_iff₀ (Real.logb_pos (by norm_num : (1:ℝ)<2) a)).mp h
  rw [one_div,Real.logb_inv] at b
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mp
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num)]
  have t := Real.logb_pos (by norm_num : (1:ℝ)<2) a
  rw [one_div,Real.logb_inv] at t
  norm_num
  linarith
lemma poly (k : ℕ) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, (k:ℝ) * Real.logb 2 ((m:ℝ)+2) ≤ a * m := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e := Real.isLittleO_log_id_atTop.bound (show 0 < a * Real.log 2 / (2 * ((k:ℝ)+1)) by positivity)
  have g : Tendsto (fun m : ℕ => (m:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun m : ℕ => (by linarith : (m:ℝ) ≤ m+2)) tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually e,eventually_ge_atTop 2] with m hm h
  have h2 : (2:ℝ) ≤ m := by exact_mod_cast h
  simp only [id_eq,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ (m:ℝ)+2)] at hm
  have b := (le_abs_self _).trans hm
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < 2 * ((k:ℝ)+1))] at b
  rw [Real.logb,← mul_div_assoc,div_le_iff₀ hl]
  nlinarith [Real.log_nonneg (by linarith : 1 ≤ (m:ℝ)+2),
    mul_le_mul_of_nonneg_left h2 (mul_pos ha hl).le]
lemma large (n q : ℕ → ℕ) (ρ : ℕ → ℝ) (hr : ∀ m, 0 ≤ ρ m) (hq : PolyBounded q)
    (h1 : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ρ m ≤ (2:ℝ)^(-(c * n m)))
    (h2 : ∃ d : ℝ, 0 < d ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, d * m ≤ n m) :
    ∃ l : ℕ, ∀ᶠ m : ℕ in atTop,
      ((n m:ℝ)+m) / Real.logb 2 (1 / ((q m:ℝ)*ρ m)) ≤ l := by
  obtain ⟨c,hc,i,hi⟩ := h1
  obtain ⟨d,hd,j,hj⟩ := h2
  obtain ⟨k,hk⟩ := hq
  obtain ⟨l,hl⟩ := exists_nat_gt ((1+1/d)/(c/2))
  refine ⟨l,?_⟩
  filter_upwards [poly k (c/2*d) (by positivity),eventually_ge_atTop i,eventually_ge_atTop j,
    eventually_ge_atTop 1] with m hm mi mj mp
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn := hj m mj
  have hn0 := lt_of_lt_of_le (mul_pos hd hm0) hn
  have hu : (q m:ℝ) ≤ ((m:ℝ)+2)^k := by exact_mod_cast hk m
  have hq0 : (q m:ℝ)*ρ m ≤ ((m:ℝ)+2)^k * (2:ℝ)^(-(c*n m)) :=
    mul_le_mul_of_nonneg_left (hi m mi) (by positivity : 0 ≤ (q m:ℝ)) |>.trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
  by_cases zero : (q m:ℝ)*ρ m = 0
  · simp [zero]
  have bound : c/2 * n m ≤ Real.logb 2 (1 / ((q m:ℝ)*ρ m)) := by
    have hqpos : 0 < (q m:ℝ)*ρ m := by
      exact lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (hr m)) (Ne.symm zero)
    have b := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hqpos hq0
    rw [Real.logb_mul (x := ((m:ℝ)+2)^k) (by positivity) (by positivity),Real.logb_pow,
      Real.logb_rpow (by norm_num) (by norm_num)] at b
    rw [one_div,Real.logb_inv]
    linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ c/2)]
  apply (div_le_iff₀ (lt_of_lt_of_le (by positivity) bound)).mpr
  have hm1 : (m:ℝ) ≤ (1/d)*n m := by
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ hd).mpr (by linarith)
  have l1 := (div_lt_iff₀ (by positivity : 0 < c/2)).mp hl
  linarith [mul_lt_mul_of_pos_right l1 hn0,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg l)]

end PRCOverlap
theorem solution (P : ZeroBitPRC) (q : ℕ → ℕ) (ρ : ℕ → ℝ) (hq : PolyBounded q)
    (hsound : P.IsSound ρ) (hqρ : ∀ lam, (q lam : ℝ) * ρ lam ≤ 1 / 2) :
    (∀ lam ℓ0 : ℕ, ((P.n lam : ℝ) + lam) / Real.logb 2 (1 / ((q lam : ℝ) * ρ lam)) ≤ ℓ0 →
        overlapFail P q ℓ0 lam ≤ (2 : ℝ) ^ (-(lam : ℝ))) ∧
    (∀ lam : ℕ, overlapFail P q (P.n lam + lam) lam ≤ (2 : ℝ) ^ (-(lam : ℝ))) ∧
    ((∃ c : ℝ, 0 < c ∧ ∃ lam₁ : ℕ, ∀ lam ≥ lam₁, ρ lam ≤ (2 : ℝ) ^ (-(c * P.n lam))) →
      (∃ c' : ℝ, 0 < c' ∧ ∃ lam₁ : ℕ, ∀ lam ≥ lam₁, c' * lam ≤ P.n lam) →
      ∃ ℓ0 : ℕ, ∀ lam : ℕ, overlapFail P q ℓ0 lam ≤ (2 : ℝ) ^ (-(lam : ℝ))) := by
  have hr (m : ℕ) : 0 ≤ ρ m := (PRCOverlap.pos _).trans (hsound m (fun _ => false))
  have enough (m l : ℕ)
      (h : ((P.n m:ℝ)+m) / Real.logb 2 (1/((q m:ℝ)*ρ m)) ≤ l) :
      overlapFail P q l m ≤ (2:ℝ)^(-(m:ℝ)) := by
    have b := PRCOverlap.counting (q m) l
      (fun (w : Fin (P.n m) → Bool) (s : Fin (P.setupCoins m) → Bool) =>
        P.decode m (P.setup m s).2 w = true) (ρ m) (hsound m)
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at b
    exact b.trans (PRCOverlap.estimate (mul_nonneg (Nat.cast_nonneg _) (hr m)) (hqρ m) h)
  have small (m : ℕ) : ((P.n m:ℝ)+m) / Real.logb 2 (1/((q m:ℝ)*ρ m)) ≤ (↑(P.n m+m : ℕ):ℝ) := by
    by_cases e : (q m:ℝ)*ρ m = 0
    · simp [e]; positivity
    have hp := lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (hr m)) (Ne.symm e)
    have g := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      ((le_div_iff₀ hp).mpr (by linarith [hqρ m]) : (2:ℝ) ≤ 1/((q m:ℝ)*ρ m))
    rw [Real.logb_self_eq_one (by norm_num)] at g
    rw [Nat.cast_add]
    exact div_le_self (by positivity) g
  refine ⟨enough,fun m => enough m _ (small m),?_⟩
  intro h1 h2
  obtain ⟨l,h⟩ := PRCOverlap.large P.n q ρ hr hq h1 h2
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨max l (∑ i ∈ Finset.range N, (P.n i + i)),fun m => enough m _ ?_⟩
  by_cases hn : N ≤ m
  · exact (hN m hn).trans (by exact_mod_cast le_max_left _ _)
  · refine (small m).trans ?_
    have z := Finset.single_le_sum (f := fun i => P.n i+i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
    exact_mod_cast z.trans (le_max_right l _)
