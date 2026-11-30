-- Prove2me | solution 1 for TestingEstimation.Dense.FF.kernel_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:03:59.762174+00:00
-- url     : https://prove2.me/submissions/3d44d658-ffa5-4e94-b351-4d2aab3f49d6

import Theorems.hex_d3.hex_a8.Thm_TestingEstimation_Dense_FF_mcdiarmid_uniform

open TestingEstimation.Dense

namespace G1Kc

theorem mean_le_mean {α : Type} [Fintype α] (f g : α → ℝ) (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_add' {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

theorem mean_sub' {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  unfold mean; rw [Finset.sum_sub_distrib, sub_div]

theorem mean_finsum {α ι : Type} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    mean (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, mean (f j) := by
  unfold mean; rw [Finset.sum_comm, Finset.sum_div]

theorem mean_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem abs_mean_le {α : Type} [Fintype α] (f : α → ℝ) :
    |mean f| ≤ mean (fun x => |f x|) := by
  unfold mean
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem mean_comp_injective {α β X : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype X] [Nonempty X] (ι : α → β) (hι : Function.Injective ι) (h : (α → X) → ℝ) :
    mean (fun u : β → X => h (u ∘ ι)) = mean h := by
  classical
  let p : β → Prop := fun b => b ∈ Set.range ι
  let e1 := Equiv.piEquivPiSubtypeProd p (fun _ => X)
  let eα : α ≃ {b // p b} := Equiv.ofInjective ι hι
  let e2 : ({b // p b} → X) ≃ (α → X) := Equiv.arrowCongr eα.symm (Equiv.refl X)
  let e : (β → X) ≃ (α → X) × ({b // ¬ p b} → X) := e1.trans (Equiv.prodCongr e2 (Equiv.refl _))
  have he : ∀ u, (e u).1 = u ∘ ι := by
    intro u; funext a
    simp [e, e1, e2, eα, Equiv.piEquivPiSubtypeProd, Equiv.arrowCongr] <;> rfl
  have hsum : ∑ u : β → X, h (u ∘ ι) = ∑ y : (α → X) × ({b // ¬ p b} → X), h y.1 := by
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← he, Equiv.apply_symm_apply]
  have hcard : Fintype.card (β → X) =
      Fintype.card (α → X) * Fintype.card ({b // ¬ p b} → X) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  unfold mean
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcard, Nat.cast_mul, ← Finset.mul_sum]
  have h1 : (Fintype.card ({b // ¬ p b} → X) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : (Fintype.card (α → X) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem mean_coord_eq {N k : ℕ} (hN : 0 < N) (j : Fin k) (p : Fin N) :
    mean (fun i : Fin k → Fin N => if i j = p then (1:ℝ) else 0) = 1 / N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h := mean_comp_injective (X := Fin N) (fun _ : Fin 1 => j) (fun a b _ => Subsingleton.elim a b)
    (fun x => if x 0 = p then (1:ℝ) else 0)
  simp only [Function.comp_apply] at h
  rw [h]
  unfold mean
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm]
  simp [Fintype.card_fun]

theorem mean_pair_eq {N k : ℕ} (hN : 0 < N) (j j' : Fin k) (hjj : j ≠ j') :
    mean (fun i : Fin k → Fin N => if i j = i j' then (1:ℝ) else 0) = 1 / N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hinj : Function.Injective (![j, j'] : Fin 2 → Fin k) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have h := mean_comp_injective (X := Fin N) (![j, j'] : Fin 2 → Fin k) hinj
    (fun x => if x 0 = x 1 then (1:ℝ) else 0)
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
  unfold mean
  rw [← Equiv.sum_comp (piFinTwoEquiv (fun _ => Fin N)).symm, Fintype.sum_prod_type]
  simp only [piFinTwoEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp [Finset.sum_ite_eq, Fintype.card_fun]
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem mean_comm' {α β : Type} [Fintype α] [Fintype β] (h : α → β → ℝ) :
    mean (fun a => mean (fun b => h a b)) = mean (fun b => mean (fun a => h a b)) := by
  unfold mean
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

theorem abs_sub_le_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : |a - b| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem noninj_le {N k : ℕ} (i : Fin k → Fin N) :
    (if Function.Injective i then (0:ℝ) else 1) ≤
      ∑ j : Fin k, ∑ j' ∈ Finset.univ.erase j, (if i j = i j' then (1:ℝ) else 0) := by
  have hnn : 0 ≤ ∑ j : Fin k, ∑ j' ∈ Finset.univ.erase j, (if i j = i j' then (1:ℝ) else 0) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  by_cases hi : Function.Injective i
  · rw [if_pos hi]; exact hnn
  · rw [if_neg hi]
    simp only [Function.Injective, not_forall] at hi
    obtain ⟨j, j', hjj, hne⟩ := hi
    calc (1:ℝ) = if i j = i j' then 1 else 0 := by rw [if_pos hjj]
      _ ≤ ∑ j'' ∈ Finset.univ.erase j, (if i j = i j'' then (1:ℝ) else 0) :=
          Finset.single_le_sum (f := fun j'' => if i j = i j'' then (1:ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ _⟩)
      _ ≤ _ := Finset.single_le_sum (f := fun j => ∑ j'' ∈ Finset.univ.erase j,
            (if i j = i j'' then (1:ℝ) else 0))
            (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ j)

end G1Kc

open TestingEstimation.Dense.FF

theorem solution {X : Type} [Fintype X] [Nonempty X] (N k : ℕ) (hN : 0 < N)
    (g : (Fin k → Fin N) → (Fin k → X) → ℝ) (hg : ∀ i x, 0 ≤ g i x ∧ g i x ≤ 1) :
    (∀ (u : Fin N → X) (p : Fin N) (a : X),
      |mean (fun i : Fin k → Fin N => g i (u ∘ i)) -
        mean (fun i : Fin k → Fin N => g i (Function.update u p a ∘ i))| ≤ (k:ℝ) / N) ∧
    |mean (fun u : Fin N → X => mean (fun i : Fin k → Fin N => g i (u ∘ i))) -
        mean (fun i : Fin k → Fin N => mean (fun x : Fin k → X => g i x))| ≤ (k:ℝ) ^ 2 / N ∧
    ∀ t : ℝ, 0 < t →
      mean (fun u : Fin N → X =>
        if t + (k:ℝ) ^ 2 / N ≤ |mean (fun i : Fin k → Fin N => g i (u ∘ i)) -
            mean (fun i : Fin k → Fin N => mean (fun x : Fin k → X => g i x))|
        then (1:ℝ) else 0) ≤ 2 * Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩

  have hbd : ∀ (u : Fin N → X) (p : Fin N) (a : X),
      |mean (fun i : Fin k → Fin N => g i (u ∘ i)) -
        mean (fun i : Fin k → Fin N => g i (Function.update u p a ∘ i))| ≤ (k:ℝ) / N := by
    intro u p a
    rw [← G1Kc.mean_sub']
    refine (G1Kc.abs_mean_le _).trans ?_
    have hpt : ∀ i : Fin k → Fin N, |g i (u ∘ i) - g i (Function.update u p a ∘ i)| ≤
        ∑ j : Fin k, (if i j = p then (1:ℝ) else 0) := by
      intro i
      have hnn : 0 ≤ ∑ j : Fin k, (if i j = p then (1:ℝ) else 0) :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      by_cases hex : ∃ j, i j = p
      · obtain ⟨j0, hj0⟩ := hex
        have h1 : (1:ℝ) ≤ ∑ j : Fin k, (if i j = p then (1:ℝ) else 0) := by
          calc (1:ℝ) = if i j0 = p then 1 else 0 := by rw [if_pos hj0]
            _ ≤ _ := Finset.single_le_sum (f := fun j => if i j = p then (1:ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ j0)
        exact (G1Kc.abs_sub_le_one (hg _ _) (hg _ _)).trans h1
      · have heq : Function.update u p a ∘ i = u ∘ i := by
          funext j
          simp only [Function.comp_apply]
          rw [Function.update_of_ne]
          intro h; exact hex ⟨j, h⟩
        rw [heq, sub_self, abs_zero]; exact hnn
    refine (G1Kc.mean_le_mean _ _ hpt).trans (le_of_eq ?_)
    rw [G1Kc.mean_finsum]
    simp only [G1Kc.mean_coord_eq hN]
    simp
    ring

  have hbias : |mean (fun u : Fin N → X => mean (fun i : Fin k → Fin N => g i (u ∘ i))) -
        mean (fun i : Fin k → Fin N => mean (fun x : Fin k → X => g i x))| ≤ (k:ℝ) ^ 2 / N := by
    rw [G1Kc.mean_comm', ← G1Kc.mean_sub']
    refine (G1Kc.abs_mean_le _).trans ?_
    have hpt : ∀ i : Fin k → Fin N,
        |mean (fun u : Fin N → X => g i (u ∘ i)) - mean (fun x : Fin k → X => g i x)| ≤
        ∑ j : Fin k, ∑ j' ∈ Finset.univ.erase j, (if i j = i j' then (1:ℝ) else 0) := by
      intro i
      refine le_trans ?_ (G1Kc.noninj_le i)
      by_cases hi : Function.Injective i
      · rw [if_pos hi, G1Kc.mean_comp_injective i hi (g i), sub_self, abs_zero]
      · rw [if_neg hi]
        apply G1Kc.abs_sub_le_one
        · constructor
          · unfold mean; exact div_nonneg (Finset.sum_nonneg (fun _ _ => (hg _ _).1)) (Nat.cast_nonneg _)
          · calc _ ≤ mean (fun _ : Fin N → X => (1:ℝ)) := G1Kc.mean_le_mean _ _ (fun _ => (hg _ _).2)
              _ = 1 := G1Kc.mean_const 1
        · constructor
          · unfold mean; exact div_nonneg (Finset.sum_nonneg (fun _ _ => (hg _ _).1)) (Nat.cast_nonneg _)
          · calc _ ≤ mean (fun _ : Fin k → X => (1:ℝ)) := G1Kc.mean_le_mean _ _ (fun _ => (hg _ _).2)
              _ = 1 := G1Kc.mean_const 1
    refine (G1Kc.mean_le_mean _ _ hpt).trans ?_
    rw [G1Kc.mean_finsum]
    have hin : ∀ j : Fin k, mean (fun i : Fin k → Fin N =>
        ∑ j' ∈ Finset.univ.erase j, (if i j = i j' then (1:ℝ) else 0)) = ((k:ℝ) - 1) / N := by
      intro j
      rw [G1Kc.mean_finsum]
      rw [Finset.sum_congr rfl (fun j' hj' => G1Kc.mean_pair_eq hN j j'
        (Ne.symm (Finset.mem_erase.1 hj').1))]
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exact absurd j.isLt (by omega)
      · rw [Nat.cast_sub (by omega)]; push_cast; ring
    simp only [hin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hNr]
    nlinarith
  refine ⟨hbd, hbias, ?_⟩
  intro t ht
  set F : (Fin N → X) → ℝ := fun u => mean (fun i : Fin k → Fin N => g i (u ∘ i)) with hF
  set M := mean (fun i : Fin k → Fin N => mean (fun x : Fin k → X => g i x)) with hM
  have hmc := mcdiarmid_uniform N F ((k:ℝ) / N) (fun u p a => hbd u p a) t ht
  have hexp : -2 * t ^ 2 / ((N:ℝ) * ((k:ℝ) / N) ^ 2) = -2 * t ^ 2 * N / (k:ℝ) ^ 2 := by
    have : (N:ℝ) * ((k:ℝ) / N) ^ 2 = (k:ℝ) ^ 2 / N := by field_simp
    rw [this, div_div_eq_mul_div]
  rw [hexp] at hmc
  obtain ⟨h1, h2⟩ := hmc
  have hpt : ∀ u, (if t + (k:ℝ) ^ 2 / N ≤ |F u - M| then (1:ℝ) else 0) ≤
      (if t ≤ F u - mean F then (1:ℝ) else 0) + (if t ≤ mean F - F u then (1:ℝ) else 0) := by
    intro u
    by_cases hc : t + (k:ℝ) ^ 2 / N ≤ |F u - M|
    · rw [if_pos hc]
      have htri : |F u - M| ≤ |F u - mean F| + |mean F - M| := abs_sub_le _ _ _
      have hb : |mean F - M| ≤ (k:ℝ) ^ 2 / N := hbias
      have : t ≤ |F u - mean F| := by linarith
      rcases le_abs'.1 this with h | h
      · rw [if_neg (by linarith), if_pos (by linarith)]; norm_num
      · rw [if_pos h]; split_ifs <;> norm_num
    · rw [if_neg hc]; split_ifs <;> norm_num
  calc _ ≤ mean (fun u => (if t ≤ F u - mean F then (1:ℝ) else 0) +
        (if t ≤ mean F - F u then (1:ℝ) else 0)) := G1Kc.mean_le_mean _ _ hpt
    _ = _ := G1Kc.mean_add' _ _
    _ ≤ _ := by linarith

