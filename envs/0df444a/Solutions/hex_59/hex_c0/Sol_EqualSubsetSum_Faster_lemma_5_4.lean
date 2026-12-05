-- Prove2me | solution 1 for EqualSubsetSum.Faster.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:00:10.285547+00:00
-- url     : https://prove2.me/submissions/708b08e7-2798-4588-8396-f8535923bdca

import Mathlib
import Definitions.hex_82.hex_16.Def_EqualSubsetSum_Faster_Rebalancing

namespace EqualSubsetSum.Faster

private noncomputable def slope (K x : ℝ) := min 1 (max 0 (x / K))

private lemma slope_mem (K x : ℝ) : slope K x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private lemma slope_opt {K : ℝ} (hK : 0 < K) (x v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (x - K * slope K x) * (v - slope K x) ≤ 0 := by
  obtain ⟨hv₀, hv₁⟩ := hv
  by_cases hx : x ≤ 0
  · simp only [slope, max_eq_left (div_nonpos_of_nonpos_of_nonneg hx hK.le), min_eq_right zero_le_one, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hx hv₀
  have hx' : 0 ≤ x / K := div_nonneg (by linarith) hK.le
  by_cases h : 1 ≤ x / K
  · simp only [slope, max_eq_right hx', min_eq_left h, mul_one]
    exact mul_nonpos_of_nonneg_of_nonpos (by have := (le_div_iff₀ hK).mp h; linarith) (by linarith)
  · simp only [slope, max_eq_right hx', min_eq_right (le_of_not_ge h)]
    have he : K * (x / K) = x := by field_simp
    rw [he, sub_self, zero_mul]

private noncomputable def pot (K x : ℝ) :=
  slope K x * x - K * (slope K x)^2 / 2 + K / 2

private lemma pot_lower {K : ℝ} (hK : 0 < K) (x v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    v * x - K * v^2 / 2 + K / 2 ≤ pot K x := by
  have h := slope_opt hK x v hv
  unfold pot
  nlinarith [mul_nonneg hK.le (sq_nonneg (v - slope K x))]

private lemma pot_step {K : ℝ} (hK : 0 < K) (x d : ℝ) :
    pot K (x+d) ≤ pot K x + slope K x * d + d^2 / (2*K) := by
  have h := slope_opt hK x (slope K (x+d)) (slope_mem ..)
  unfold pot
  apply (sub_le_iff_le_add').mp
  apply (le_div_iff₀ (show 0 < 2*K by positivity)).mpr
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hK.le h,
    sq_nonneg (K * (slope K (x+d) - slope K x) - d)]

private lemma list_bound {α : Type*} (l : List α) (f : α → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ l, |f x| ≤ B := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨max |f a| B, hB.trans (le_max_right ..), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left ..
    · exact (h x hx).trans (le_max_right ..)

private lemma sum_dom {α : Type*} (l : List α) (f g : α → ℝ) (c : ℝ)
    (h : ∀ x ∈ l, f x ≤ c * g x) : (l.map f).sum ≤ c * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (h a (by simp)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private lemma v_attain {ι : Type} [Fintype ι] [Nonempty ι] (L : ι → List (ℝ × ℝ)) (τ : ℝ) :
    ∃ i, ((L i).map fun ab => ab.1 ^ τ * ab.2 ^ (1-τ)).sum = Vfun L τ := by
  classical
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => ((L i).map fun ab => ab.1 ^ τ * ab.2 ^ (1-τ)).sum)
  exact ⟨i, he.symm⟩

private lemma pair_step {K B u a b : ℝ} (hK : 0 < K) (hu : 0 < u) (ha : 0 < a) (hb : 0 < b)
    (hd : |Real.log b - Real.log a| ≤ B) :
    a * Real.exp (pot K (Real.log (u*b/a))) ≤
      Real.exp (pot K (Real.log u) + B^2/(2*K)) *
      (a ^ (1-slope K (Real.log u)) * b ^ (1-(1-slope K (Real.log u)))) := by
  let x := Real.log u
  let d := Real.log b - Real.log a
  have he : Real.log (u*b/a) = x+d := by
    rw [Real.log_div (by positivity) ha.ne', Real.log_mul hu.ne' hb.ne']; dsimp [x,d]; ring
  have hd₂ : d^2 ≤ B^2 := by
    have hp := abs_le.mp hd
    dsimp [d]
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ B+(Real.log b-Real.log a) by linarith [hp.1])]
  have h := (pot_step hK x d).trans (add_le_add_right (div_le_div_of_nonneg_right hd₂ (by positivity : 0 ≤ 2*K)) _)
  rw [he, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add]
  conv_lhs => lhs; rw [← Real.exp_log ha]
  rw [← Real.exp_add, Real.exp_le_exp]
  change Real.log a + pot K (x+d) ≤ pot K x + B^2/(2*K) + (Real.log a * (1-slope K x) + Real.log b * (1-(1-slope K x)))
  dsimp [d] at h
  linarith only [h] 

private lemma start_bound {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    1+u ≤ 2 * Real.exp (pot K (Real.log u)) := by
  have h₀ := pot_lower hK (Real.log u) 0 (by constructor <;> norm_num)
  have h₁ := pot_lower hK (Real.log u) 1 (by constructor <;> norm_num)
  have hA := Real.exp_le_exp.mpr (show 0 ≤ pot K (Real.log u) by nlinarith)
  have hB := Real.exp_le_exp.mpr (show Real.log u ≤ pot K (Real.log u) by nlinarith)
  rw [Real.exp_zero] at hA; rw [Real.exp_log hu] at hB; linarith

private lemma end_bound {K u : ℝ} (hK : 0 < K) (hu : 0 < u) :
    Real.exp (pot K (Real.log u)) ≤ Real.exp (K/2) * (1+u) := by
  have hs := slope_mem K (Real.log u)
  have h : slope K (Real.log u) * Real.log u ≤ max 0 (Real.log u) := by
    by_cases hx : 0 ≤ Real.log u
    · rw [max_eq_right hx]; simpa using mul_le_mul_of_nonneg_right hs.2 hx
    · rw [max_eq_left (le_of_not_ge hx)]; exact mul_nonpos_of_nonneg_of_nonpos hs.1 (le_of_not_ge hx)
  have h' : pot K (Real.log u) ≤ K/2 + max 0 (Real.log u) := by
    unfold pot; nlinarith [mul_nonneg hK.le (sq_nonneg (slope K (Real.log u)))]
  refine (Real.exp_le_exp.mpr h').trans ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases le_total 0 (Real.log u) with hx | hx
  · rw [max_eq_right hx, Real.exp_log hu]; linarith
  · rw [max_eq_left hx, Real.exp_zero]; linarith

private lemma iter_bound {ι : Type} [Fintype ι] [Nonempty ι] (L : ι → List (ℝ × ℝ))
    (hpos : ∀ i, ∀ ab ∈ L i, 0 < ab.1 ∧ 0 < ab.2) {K B A : ℝ} (hK : 0 < K)
    (hB : ∀ i, ∀ ab ∈ L i, |Real.log ab.2 - Real.log ab.1| ≤ B)
    (hA : 0 ≤ A) (hv : ∀ τ ∈ Set.Icc (0 : ℝ) 1, Vfun L τ ≤ A) (n : ℕ) (u : ℝ) (hu : 0 < u) :
    Ffun L n u ≤ (2 * A^n * Real.exp ((n:ℝ) * (B^2/(2*K)))) * Real.exp (pot K (Real.log u)) := by
  classical
  induction n generalizing u with
  | zero => simpa [Ffun] using start_bound hK hu
  | succ n ih =>
    let τ := 1 - slope K (Real.log u)
    have hs := slope_mem K (Real.log u)
    have hτ : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by dsimp [τ]; linarith [hs.1]⟩
    obtain ⟨i, hi⟩ := v_attain L τ
    let C := 2 * A^n * Real.exp ((n:ℝ) * (B^2/(2*K)))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let D := Real.exp (pot K (Real.log u) + B^2/(2*K))
    have hD : 0 ≤ D := (Real.exp_pos _).le
    change Finset.univ.inf' _ _ ≤ _
    refine (Finset.inf'_le _ (Finset.mem_univ i)).trans ?_
    refine (sum_dom (L i) _ (fun ab => ab.1 ^ τ * ab.2 ^ (1-τ)) (C*D) ?_).trans ?_
    · intro ab hab
      obtain ⟨ha,hb⟩ := hpos i ab hab
      calc
        _ ≤ ab.1 * (C * Real.exp (pot K (Real.log (u*ab.2/ab.1)))) := mul_le_mul_of_nonneg_left (ih _ (by positivity)) ha.le
        _ = C * (ab.1 * Real.exp (pot K (Real.log (u*ab.2/ab.1)))) := by ring
        _ ≤ C * (D * (ab.1 ^ τ * ab.2 ^ (1-τ))) := mul_le_mul_of_nonneg_left (pair_step hK hu ha hb (hB i ab hab)) hC
        _ = _ := by ring
    · rw [hi]
      refine (mul_le_mul_of_nonneg_left (hv τ hτ) (mul_nonneg hC hD)).trans ?_
      dsimp [C,D]
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, Real.exp_add, pow_succ]
      exact le_of_eq (by ring)

theorem _root_.solution {ι : Type} [Fintype ι] [Nonempty ι] (L : ι → List (ℝ × ℝ))
    (hne : ∀ i, L i ≠ []) (hpos : ∀ i, ∀ ab ∈ L i, 0 < ab.1 ∧ 0 < ab.2) :
    ∃ c₀ : ℝ, ∀ aStar : ℝ, (∀ τ ∈ Set.Icc (0 : ℝ) 1, Vfun L τ ≤ aStar) →
      ∀ (t : ℕ) (u : ℝ), 0 < u →
        Ffun L t u ≤ (2 : ℝ) ^ (c₀ * Real.sqrt t) * aStar ^ t * (1 + u) := by
  classical
  choose b hb hb' using fun i => list_bound (L i) (fun ab => Real.log ab.2 - Real.log ab.1)
  let B := Finset.univ.sup' Finset.univ_nonempty b
  have hB i (ab : ℝ × ℝ) (h : ab ∈ L i) : |Real.log ab.2 - Real.log ab.1| ≤ B :=
    (hb' i ab h).trans (Finset.le_sup' b (Finset.mem_univ i))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(Real.log 2 + B^2/2 + 1/2) / Real.log 2, ?_⟩
  intro A hv t u hu
  obtain ⟨i,hi⟩ := v_attain L 0
  have ha : 0 ≤ A := by
    refine le_trans ?_ (hv 0 (by constructor <;> norm_num))
    rw [← hi]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨ab,hab,rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (Real.rpow_nonneg (hpos i ab hab).1.le _) (Real.rpow_nonneg (hpos i ab hab).2.le _)
  by_cases ht : t = 0
  · subst t; simp [Ffun]
  let K := Real.sqrt t
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht
  have hK₁ : 1 ≤ K := by dsimp [K]; simpa using Real.sqrt_le_sqrt ht₁
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK₁
  have hKt : K^2 = t := Real.sq_sqrt (Nat.cast_nonneg _)
  have he : (t:ℝ)*(B^2/(2*K)) = (B^2/2)*K := by rw [← hKt]; field_simp <;> ring
  have hcoef : 2 * Real.exp ((t:ℝ)*(B^2/(2*K))) * Real.exp (K/2) ≤
      (2:ℝ)^(((Real.log 2 + B^2/2 + 1/2) / Real.log 2)*K) := by
    rw [he, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    conv_lhs => lhs; lhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hh : Real.log 2 * (((Real.log 2 + B^2/2 + 1/2) / Real.log 2)*K) = (Real.log 2 + B^2/2 + 1/2)*K := by field_simp
    rw [hh]; nlinarith [mul_nonneg hlog.le (sub_nonneg.mpr hK₁)]
  calc
    _ ≤ _ := iter_bound L hpos hK hB ha hv t u hu
    _ ≤ (2 * A^t * Real.exp ((t:ℝ)*(B^2/(2*K)))) * (Real.exp (K/2) * (1+u)) := by gcongr; exact end_bound hK hu
    _ = (2 * Real.exp ((t:ℝ)*(B^2/(2*K))) * Real.exp (K/2)) * A^t * (1+u) := by ring
    _ ≤ _ := by gcongr

end EqualSubsetSum.Faster
