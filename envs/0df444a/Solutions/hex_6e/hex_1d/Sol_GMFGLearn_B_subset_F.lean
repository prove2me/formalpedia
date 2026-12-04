-- Prove2me | solution 1 for GMFGLearn.B_subset_F
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:18:07.124622+00:00
-- url     : https://prove2.me/submissions/69f99d84-0ba2-4153-9305-763ba76d09e0

import Mathlib
import Definitions.hex_5e.hex_f4.Def_GMFGLearn_Smoothing

open GMFGLearn

namespace GMFGLearnAux

theorem quot_deriv (e Z d Z' : ℝ) (hZ : Z ≠ 0) :
    (e * d * Z - e * Z') / Z ^ 2 = e / Z * (d - Z' / Z) := by
  field_simp

theorem hasDeriv_soft {n : ℕ} (v d : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (v i + t * d i) / ∑ j, Real.exp (v j + t * d j))
      (Real.exp (v i + t * d i) / (∑ j, Real.exp (v j + t * d j)) *
        (d i - ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j)) t := by
  have hZ : 0 < ∑ j, Real.exp (v j + t * d j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  have he : ∀ j, HasDerivAt (fun t : ℝ => Real.exp (v j + t * d j))
      (Real.exp (v j + t * d j) * d j) t := fun j => by
    have h1 : HasDerivAt (fun t : ℝ => v j + t * d j) (d j) t := by
      have h0 := ((hasDerivAt_id t).mul_const (d j)).const_add (v j)
      rw [one_mul] at h0
      exact h0
    exact h1.exp
  have hs : HasDerivAt (fun t : ℝ => ∑ j, Real.exp (v j + t * d j))
      (∑ j, Real.exp (v j + t * d j) * d j) t := HasDerivAt.fun_sum fun j _ => he j
  have hq := (he i).div hs hZ.ne'
  have e1 : ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j =
      (∑ j, Real.exp (v j + t * d j) * d j) / ∑ k, Real.exp (v k + t * d k) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e1, ← quot_deriv _ _ _ _ hZ.ne']
  exact hq

theorem cs_bound {n : ℕ} (s a d : Fin n → ℝ) (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∑ i, s i = 1) :
    |∑ i, a i * (s i * (d i - ∑ j, s j * d j))| ≤
      Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, d i ^ 2) := by
  have hsle : ∀ i, s i ≤ 1 := fun i => by
    rw [← hs1]
    exact Finset.single_le_sum (fun j _ => hs0 j) (Finset.mem_univ i)
  set m := ∑ j, s j * d j with hm
  have hb : ∑ i, (s i * (d i - m)) ^ 2 ≤ ∑ i, d i ^ 2 := by
    have h1 : ∑ i, (s i * (d i - m)) ^ 2 ≤ ∑ i, s i * (d i - m) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [hs0 i, hsle i]) (sq_nonneg _)
    have h2 : ∑ i, s i * (d i - m) ^ 2 = ∑ i, s i * d i ^ 2 - m ^ 2 := by
      have e : ∀ i, s i * (d i - m) ^ 2 = s i * d i ^ 2 - 2 * m * (s i * d i) + m ^ 2 * s i :=
        fun i => by ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, ← hm]
      ring
    have h3 : ∑ i, s i * d i ^ 2 ≤ ∑ i, d i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_of_le_one_left (sq_nonneg _) (hsle i)
    nlinarith [sq_nonneg m]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => s i * (d i - m))
  have h4 : (∑ i, a i * (s i * (d i - m))) ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, d i ^ 2 :=
    le_trans hcs (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have h5 := Real.abs_le_sqrt h4
  rwa [Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h5

theorem soft_lip {n : ℕ} (u v : Fin n → ℝ) :
    Real.sqrt (∑ i, (Real.exp (u i) / (∑ j, Real.exp (u j)) -
        Real.exp (v i) / ∑ j, Real.exp (v j)) ^ 2) ≤
      Real.sqrt (∑ i, (u i - v i) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set a : Fin n → ℝ := fun i => Real.exp (u i) / (∑ j, Real.exp (u j)) -
    Real.exp (v i) / ∑ j, Real.exp (v j) with ha
  set d : Fin n → ℝ := fun i => u i - v i with hd
  set φ : ℝ → ℝ := fun t =>
    ∑ i, a i * (Real.exp (v i + t * d i) / ∑ j, Real.exp (v j + t * d j)) with hφ
  have i0 : Fin n := ⟨0, hn⟩
  have hZ : ∀ t : ℝ, 0 < ∑ j, Real.exp (v j + t * d j) := fun t =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i0, Finset.mem_univ i0⟩
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (∑ i, a i * (Real.exp (v i + t * d i) / (∑ j, Real.exp (v j + t * d j)) *
        (d i - ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j))) t :=
    fun t => HasDerivAt.fun_sum fun i _ => (hasDeriv_soft v d i t).const_mul (a i)
  have hbound : ∀ t ∈ (Set.univ : Set ℝ),
      ‖∑ i, a i * (Real.exp (v i + t * d i) / (∑ j, Real.exp (v j + t * d j)) *
        (d i - ∑ j, Real.exp (v j + t * d j) / (∑ k, Real.exp (v k + t * d k)) * d j))‖ ≤
      Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, d i ^ 2) := by
    intro t _
    rw [Real.norm_eq_abs]
    refine cs_bound (fun i => Real.exp (v i + t * d i) / ∑ j, Real.exp (v j + t * d j)) a d
      (fun i => div_nonneg (Real.exp_pos _).le (hZ t).le) ?_
    rw [← Finset.sum_div, div_self (hZ t).ne']
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hderiv t).hasDerivWithinAt) hbound (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  have h1 : φ 1 - φ 0 = ∑ i, a i ^ 2 := by
    have e1 : ∀ i, v i + 1 * d i = u i := fun i => by simp [hd]
    have e0 : ∀ i, v i + 0 * d i = v i := fun i => by simp
    simp only [hφ, e1, e0, ← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq]
  rw [h1, sub_zero, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hmv
  have hA0 : 0 ≤ Real.sqrt (∑ i, a i ^ 2) := Real.sqrt_nonneg _
  have hD0 : 0 ≤ Real.sqrt (∑ i, d i ^ 2) := Real.sqrt_nonneg _
  have hAA : Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, a i ^ 2) = ∑ i, a i ^ 2 :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rcases eq_or_lt_of_le hA0 with h0 | hpos
  · rw [← h0]
    exact hD0
  · exact le_of_mul_le_mul_left (by rw [hAA]; exact hmv) hpos


theorem l2_le_l1 {n : ℕ} (v : Fin n → ℝ) : Real.sqrt (∑ i, v i ^ 2) ≤ ∑ i, |v i| := by
  have hS : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Real.sqrt_le_iff]
  refine ⟨hS, ?_⟩
  calc ∑ i, v i ^ 2 = ∑ i, |v i| * |v i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← sq, sq_abs]
    _ ≤ ∑ i, |v i| * ∑ j, |v j| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i, |v i|) ^ 2 := by rw [← Finset.sum_mul, sq]

theorem part1 (n : ℕ) (h : ℝ → ℝ) (x : Fin n → ℝ) (hx : AllEqual x) :
    softmaxH h x = argmaxE x := by
  funext i
  have hmem : i ∈ argmaxSet x := by
    simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    exact (hx j i).le
  have hall : argmaxSet x = Finset.univ := by
    ext j
    simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro k
    exact (hx k j).le
  have hp : argmaxE x i = 1 / ((argmaxSet x).card : ℝ) := by
    unfold argmaxE
    exact if_pos hmem
  rw [hp, hall, Finset.card_univ, Fintype.card_fin]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact i.elim0)).ne'
  have hZ : ∑ j, Real.exp (h (x j)) = n * Real.exp (h (x i)) := by
    rw [Finset.sum_congr rfl fun j _ => by rw [hx j i]]
    simp
  unfold softmaxH
  rw [hZ]
  field_simp

theorem part2 (n : ℕ) (c' : ℝ) (h : ℝ → ℝ)
    (hh : ∀ a b : ℝ, b ≤ a → c' * (a - b) ≤ h a - h b) (x : Fin n → ℝ) (hne : ¬ AllEqual x) :
    l2 (softmaxH h x - argmaxE x) ≤ 2 * (n : ℝ) * Real.exp (-(c' * gap x)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (fun i => i.elim0) hne
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨is, -, hmax0⟩ := Finset.exists_max_image Finset.univ x ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmax : ∀ j, x j ≤ x is := fun j => hmax0 j (Finset.mem_univ j)
  have : Nonempty (Fin n) := ⟨is⟩
  have hM : ∀ i, i ∈ argmaxSet x ↔ x i = x is := by
    intro i
    simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => le_antisymm (hmax i) (hi is), fun e j => by rw [e]; exact hmax j⟩
  have hxmax : xmax x = x is := by
    unfold xmax
    exact le_antisymm (ciSup_le hmax) (le_ciSup (Set.finite_range x).bddAbove is)
  -- a non-maximal coordinate exists
  obtain ⟨j0, hj0⟩ : ∃ j, x j < x is := by
    by_contra hc
    push Not at hc
    apply hne
    intro i j
    rw [le_antisymm (hmax i) (hc i), le_antisymm (hmax j) (hc j)]
  have hTne : {t : ℝ | ∃ j, x j = t ∧ t < xmax x}.Nonempty := ⟨x j0, j0, rfl, by rw [hxmax]; exact hj0⟩
  have hTbdd : BddAbove {t : ℝ | ∃ j, x j = t ∧ t < xmax x} := ⟨xmax x, fun t ht => ht.choose_spec.2.le⟩
  have hgap0 : 0 ≤ gap x := by
    unfold gap
    have := csSup_le hTne (fun t ht => (ht.choose_spec.2).le)
    linarith
  have hgap : ∀ j, j ∉ argmaxSet x → gap x ≤ x is - x j := by
    intro j hj
    have hlt : x j < x is := lt_of_le_of_ne (hmax j) (fun e => hj ((hM j).mpr e))
    have := le_csSup hTbdd (show x j ∈ {t : ℝ | ∃ j, x j = t ∧ t < xmax x} from
      ⟨j, rfl, by rw [hxmax]; exact hlt⟩)
    unfold gap
    rw [hxmax] at this ⊢
    linarith
  -- notation
  set E : Fin n → ℝ := fun i => Real.exp (h (x i)) with hE
  set Z : ℝ := ∑ j, E j with hZdef
  have hEpos : ∀ i, 0 < E i := fun i => Real.exp_pos _
  have hZpos : 0 < Z := Finset.sum_pos (fun j _ => hEpos j) ⟨is, Finset.mem_univ is⟩
  have hs : ∀ i, softmaxH h x i = E i / Z := fun i => rfl
  have hs0 : ∀ i, 0 ≤ E i / Z := fun i => div_nonneg (hEpos i).le hZpos.le
  have hsum : ∑ i, E i / Z = 1 := by rw [← Finset.sum_div, div_self hZpos.ne']
  have hmemS : is ∈ argmaxSet x := (hM is).mpr rfl
  have hm : 0 < ((argmaxSet x).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨is, hmemS⟩
  have hEM : ∀ i ∈ argmaxSet x, E i = E is := fun i hi => by
    simp only [hE]
    rw [(hM i).mp hi]
  have hZge : ((argmaxSet x).card : ℝ) * E is ≤ Z := by
    have h1 : ∑ i ∈ argmaxSet x, E i = ((argmaxSet x).card : ℝ) * E is := by
      rw [Finset.sum_congr rfl hEM, Finset.sum_const, nsmul_eq_mul]
    rw [← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => (hEpos i).le)
  have hp1 : ∀ i ∈ argmaxSet x, argmaxE x i = 1 / ((argmaxSet x).card : ℝ) := fun i hi => by
    unfold argmaxE
    exact if_pos hi
  have hp0 : ∀ i, i ∉ argmaxSet x → argmaxE x i = 0 := fun i hi => by
    unfold argmaxE
    exact if_neg hi
  -- the l1 distance is twice the mass outside the argmax set
  have hl1 : ∑ i, |softmaxH h x i - argmaxE x i| = 2 * ∑ i ∈ (argmaxSet x)ᶜ, E i / Z := by
    rw [← Finset.sum_add_sum_compl (argmaxSet x)]
    have hA : ∑ i ∈ argmaxSet x, |softmaxH h x i - argmaxE x i| =
        1 - ∑ i ∈ argmaxSet x, E i / Z := by
      have e : ∀ i ∈ argmaxSet x, |softmaxH h x i - argmaxE x i| =
          1 / ((argmaxSet x).card : ℝ) - E i / Z := by
        intro i hi
        rw [hp1 i hi, hs, abs_sub_comm, abs_of_nonneg]
        rw [sub_nonneg, hEM i hi, div_le_div_iff₀ hZpos hm]
        linarith
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      congr 1
      field_simp
    have hB : ∑ i ∈ (argmaxSet x)ᶜ, |softmaxH h x i - argmaxE x i| =
        ∑ i ∈ (argmaxSet x)ᶜ, E i / Z := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hp0 i (Finset.mem_compl.mp hi), hs, sub_zero, abs_of_nonneg (hs0 i)]
    have hC : ∑ i ∈ argmaxSet x, E i / Z + ∑ i ∈ (argmaxSet x)ᶜ, E i / Z = 1 := by
      rw [Finset.sum_add_sum_compl, hsum]
    rw [hA, hB]
    linarith
  have hmass : ∑ i ∈ (argmaxSet x)ᶜ, E i / Z ≤ (n : ℝ) * Real.exp (-(c' * gap x)) := by
    rcases le_or_gt 0 c' with hc | hc
    · have hterm : ∀ i ∈ (argmaxSet x)ᶜ, E i / Z ≤ Real.exp (-(c' * gap x)) := by
        intro i hi
        have hi' := Finset.mem_compl.mp hi
        have hZE : E is ≤ Z := Finset.single_le_sum (fun j _ => (hEpos j).le) (Finset.mem_univ is)
        have h1 : E i / Z ≤ E i / E is :=
          div_le_div_of_nonneg_left (hEpos i).le (hEpos is) hZE
        have h2 : E i / E is = Real.exp (h (x i) - h (x is)) := by
          simp only [hE]
          rw [Real.exp_sub]
        have h3 := hh (x is) (x i) (hmax i)
        have h4 := mul_le_mul_of_nonneg_left (hgap i hi') hc
        rw [h2] at h1
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith))
      calc ∑ i ∈ (argmaxSet x)ᶜ, E i / Z
          ≤ ∑ _i ∈ (argmaxSet x)ᶜ, Real.exp (-(c' * gap x)) := Finset.sum_le_sum hterm
        _ = (((argmaxSet x)ᶜ).card : ℝ) * Real.exp (-(c' * gap x)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * Real.exp (-(c' * gap x)) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have := Finset.card_le_univ ((argmaxSet x)ᶜ)
            rw [Fintype.card_fin] at this
            exact_mod_cast this
    · have h1 : ∑ i ∈ (argmaxSet x)ᶜ, E i / Z ≤ 1 := by
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hs0 i)
      have h2 : 1 ≤ Real.exp (-(c' * gap x)) := by
        apply Real.one_le_exp
        nlinarith
      nlinarith
  calc l2 (softmaxH h x - argmaxE x)
      ≤ ∑ i, |softmaxH h x i - argmaxE x i| := by
        unfold l2
        exact l2_le_l1 (fun i => softmaxH h x i - argmaxE x i)
    _ = 2 * ∑ i ∈ (argmaxSet x)ᶜ, E i / Z := hl1
    _ ≤ 2 * ((n : ℝ) * Real.exp (-(c' * gap x))) := by linarith
    _ = 2 * (n : ℝ) * Real.exp (-(c' * gap x)) := by ring


theorem lemma6 (n : ℕ) (c : ℝ) (h : ℝ → ℝ)
    (hh : ∀ a b : ℝ, b ≤ a → h a - h b ≤ c * (a - b) ∧ h b - h a ≤ c * (a - b))
    (x y : Fin n → ℝ) :
    l2 (softmaxH h x - softmaxH h y) ≤ c * l2 (x - y) := by
  have hc : 0 ≤ c := by
    have := hh 1 0 (by norm_num)
    linarith [this.1, this.2]
  have habs : ∀ i, (h (x i) - h (y i)) ^ 2 ≤ (c * (x i - y i)) ^ 2 := by
    intro i
    rcases le_total (y i) (x i) with hle | hle
    · have := hh (x i) (y i) hle
      exact sq_le_sq' (by linarith [this.2]) this.1
    · have := hh (y i) (x i) hle
      have e : (c * (x i - y i)) ^ 2 = (c * (y i - x i)) ^ 2 := by ring
      rw [e]
      exact sq_le_sq' (by linarith [this.1]) this.2
  have h1 := soft_lip (fun i => h (x i)) (fun i => h (y i))
  have h2 : Real.sqrt (∑ i, (h (x i) - h (y i)) ^ 2) ≤ c * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
    calc Real.sqrt (∑ i, (h (x i) - h (y i)) ^ 2)
        ≤ Real.sqrt (∑ i, (c * (x i - y i)) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => habs i)
      _ = c * Real.sqrt (∑ i, (x i - y i) ^ 2) := by
          simp only [mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  simpa [l2, softmaxH] using le_trans h1 h2

end GMFGLearnAux

theorem solution (n : ℕ) (c c' : ℝ) (hc : 0 < c) (hc' : 0 < c') :
    (BSet c c' : Set ((Fin n → ℝ) → Fin n → ℝ)) ⊆ FSet c c' := by
  rintro g ⟨h, hh, rfl⟩
  refine ⟨fun x y => GMFGLearnAux.lemma6 n c h (fun a b hab => ?_) x y, fun x => ⟨?_, ?_⟩⟩
  · have h1 := hh a b hab
    have h2 := mul_nonneg hc'.le (sub_nonneg.mpr hab)
    have h3 := mul_nonneg hc.le (sub_nonneg.mpr hab)
    exact ⟨h1.2, by linarith [h1.1]⟩
  · exact GMFGLearnAux.part1 n h x
  · intro hne
    have := GMFGLearnAux.part2 n c' h (fun a b hab => (hh a b hab).1) x hne
    simpa [Fintype.card_fin] using this
