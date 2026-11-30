-- Prove2me | solution 1 for TestingEstimation.Dense.FF.iid_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:22.99104+00:00
-- url     : https://prove2.me/submissions/f155d442-0153-46de-9545-198896b7c947

import Theorems.hex_f7.hex_e8.Thm_TestingEstimation_Dense_FF_structure_seed
import Theorems.hex_1e.hex_96.Thm_TestingEstimation_Dense_FF_family_union_bound

noncomputable section
open TestingEstimation.Dense

section ClassicalPart
attribute [local instance] Classical.propDecidable

namespace G4I

theorem mean_comp_of_fiber {α β : Type} [Fintype α] [Fintype β] [Nonempty α]
    (π : α → β) (H : ℕ) (hH : ∀ b, (Finset.univ.filter (fun a => π a = b)).card = H)
    (g : β → ℝ) : mean (fun a => g (π a)) = mean g := by
  unfold mean
  have h1 : ∑ a, g (π a) = ∑ b, (H : ℝ) * g b := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun a => g (π a))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.1 ha).2])]
    simp [hH b]
  have h2 : (Fintype.card α : ℝ) = H * Fintype.card β := by
    have := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    simp only [hH, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have hα : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hH0 : (H:ℝ) ≠ 0 := by
    intro h; rw [h2, h, zero_mul] at hα; exact lt_irrefl _ hα
  rw [h1, h2, ← Finset.mul_sum]
  field_simp

theorem fiber_card_eq {α β : Type} [Fintype α] (π : α → β) (b b' : β)
    (e : α ≃ α) (he : ∀ a, π a = b ↔ π (e a) = b') :
    (Finset.univ.filter (fun a => π a = b)).card =
      (Finset.univ.filter (fun a => π a = b')).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (he a).1 ha
  · intro a _ a' _ h; exact e.injective h
  · intro c hc
    refine ⟨e.symm c, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact (he _).2 (by simpa using hc)

theorem mean_comp_of_symm {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (π : α → β) (hsym : ∀ b b', ∃ e : α ≃ α, ∀ a, π a = b ↔ π (e a) = b')
    (g : β → ℝ) : mean (fun a => g (π a)) = mean g := by
  obtain ⟨b0⟩ := ‹Nonempty β›
  refine mean_comp_of_fiber π (Finset.univ.filter (fun a => π a = b0)).card (fun b => ?_) g
  obtain ⟨e, he⟩ := hsym b b0
  exact fiber_card_eq π b b0 e he

end G4I
end ClassicalPart

namespace G4I

theorem mean_mono' {α : Type} [Fintype α] (f g : α → ℝ) (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)

theorem mean_add {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  unfold mean; rw [Finset.sum_add_distrib, add_div]

theorem mean_sub {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  unfold mean; rw [Finset.sum_sub_distrib, sub_div]

theorem mean_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, Finset.card_univ, this]

theorem mean_smul {α : Type} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  unfold mean; rw [← Finset.mul_sum, mul_div_assoc]

theorem mean_sum {α ι : Type} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    mean (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean (f i) := by
  unfold mean; rw [Finset.sum_comm, Finset.sum_div]

theorem mod_class_card (N T : ℕ) (hT : 0 < T) (c : ℕ) :
    (Finset.univ.filter (fun p : Fin N => p.val % T = c)).card ≤ N / T + 1 := by
  have h := Finset.card_le_card_of_injOn (fun p : Fin N => p.val / T)
    (s := Finset.univ.filter (fun p : Fin N => p.val % T = c)) (t := Finset.range (N / T + 1))
    (fun p _ => by
      simp only [Finset.coe_range, Set.mem_Iio]
      have : p.val / T ≤ N / T := Nat.div_le_div_right p.isLt.le
      omega)
    (fun p hp q hq hpq => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
      apply Fin.ext
      have h1 := Nat.div_add_mod p.val T
      have h2 := Nat.div_add_mod q.val T
      simp only at hpq
      rw [hp] at h1; rw [hq] at h2
      rw [← h1, ← h2, hpq])
  simpa using h

theorem pair_collision (N T : ℕ) (hT : 0 < T) (hN : 0 < N) :
    mean (fun x : Fin N × Fin N => if x.1.val % T = x.2.val % T then (1:ℝ) else 0) ≤
      1 / T + 1 / N := by
  unfold mean
  rw [Fintype.card_prod, Fintype.card_fin]
  have hsum : ∑ x : Fin N × Fin N, (if x.1.val % T = x.2.val % T then (1:ℝ) else 0) ≤
      N * ((N:ℝ) / T + 1) := by
    rw [Fintype.sum_prod_type]
    calc _ ≤ ∑ _p : Fin N, ((N:ℝ) / T + 1) := Finset.sum_le_sum (fun p _ => by
            rw [Finset.sum_boole]
            have h1 := mod_class_card N T hT (p.val % T)
            have h2 : (Finset.univ.filter (fun q : Fin N => p.val % T = q.val % T)) =
                Finset.univ.filter (fun q : Fin N => q.val % T = p.val % T) := by
              ext q; simp [eq_comm]
            rw [h2]
            have h3 : ((N / T : ℕ) : ℝ) ≤ (N:ℝ) / T := Nat.cast_div_le
            have : ((Finset.univ.filter (fun q : Fin N => q.val % T = p.val % T)).card : ℝ) ≤
                ((N / T + 1 : ℕ) : ℝ) := by exact_mod_cast h1
            push_cast at this
            linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  calc _ ≤ (N * ((N:ℝ) / T + 1)) / ((N * N : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = 1 / T + 1 / N := by push_cast; field_simp

theorem pair_mean {k N T : ℕ} (hT : 0 < T) (hN : 0 < N) (r r' : Fin k) (hrr : r ≠ r') :
    mean (fun i : Fin k → Fin N =>
      if (i r).val % T = (i r').val % T then (1:ℝ) else 0) ≤ 1 / T + 1 / N := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hsym := mean_comp_of_symm (fun i : Fin k → Fin N => (i r, i r')) ?_
    (fun x : Fin N × Fin N => if x.1.val % T = x.2.val % T then (1:ℝ) else 0)
  · rw [show (fun i : Fin k → Fin N => if (i r).val % T = (i r').val % T then (1:ℝ) else 0) =
        (fun i => (fun x : Fin N × Fin N => if x.1.val % T = x.2.val % T then (1:ℝ) else 0)
          (i r, i r')) from rfl, hsym]
    exact pair_collision N T hT hN
  · rintro ⟨p, q⟩ ⟨p', q'⟩
    refine ⟨Equiv.piCongrRight (fun j => if j = r then Equiv.swap p p'
      else if j = r' then Equiv.swap q q' else Equiv.refl _), fun i => ?_⟩
    have hr'r : ¬ r' = r := fun h => hrr h.symm
    set F : Fin k → (Fin N ≃ Fin N) := fun j => if j = r then Equiv.swap p p'
      else if j = r' then Equiv.swap q q' else Equiv.refl _ with hF
    have e1 : (Equiv.piCongrRight F) i r = Equiv.swap p p' (i r) := by
      simp [Equiv.piCongrRight_apply, hF]
    have e2 : (Equiv.piCongrRight F) i r' = Equiv.swap q q' (i r') := by
      simp [Equiv.piCongrRight_apply, hF, hr'r]
    show (i r, i r') = (p, q) ↔ ((Equiv.piCongrRight F) i r, (Equiv.piCongrRight F) i r') = (p', q')
    rw [e1, e2, Prod.mk.injEq, Prod.mk.injEq, Equiv.swap_apply_eq_iff, Equiv.swap_apply_eq_iff,
      Equiv.swap_apply_right, Equiv.swap_apply_right]

theorem unbalanced {X A : Type} [Fintype X] (k N T : ℕ) (hT : 0 < T) (hN : 0 < N)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (u : Fin N → X) (φ : Fin N → A) :
    mean (fun i : Fin k → Fin N => P (u ∘ i) (φ ∘ i)) ≤
      mean (fun i : Fin k → Fin N =>
        if Function.Injective ((fun p : Fin N => (⟨p.val % T, Nat.mod_lt _ hT⟩ : Fin T)) ∘ i)
        then P (u ∘ i) (φ ∘ i) else 0) +
      (k:ℝ)^2 / (2 * T) + (k:ℝ)^2 / (2 * N) := by
  set b : Fin N → Fin T := fun p => ⟨p.val % T, Nat.mod_lt _ hT⟩ with hb
  set off := Finset.univ.filter (fun x : Fin k × Fin k => x.1 ≠ x.2) with hoff
  have hpt : ∀ i : Fin k → Fin N, P (u ∘ i) (φ ∘ i) ≤
      (if Function.Injective (b ∘ i) then P (u ∘ i) (φ ∘ i) else 0) +
      (1/2) * ∑ x ∈ off, (if (i x.1).val % T = (i x.2).val % T then (1:ℝ) else 0) := by
    intro i
    have hs0 : 0 ≤ ∑ x ∈ off, (if (i x.1).val % T = (i x.2).val % T then (1:ℝ) else 0) :=
      Finset.sum_nonneg (fun x _ => by split_ifs <;> norm_num)
    by_cases hinj : Function.Injective (b ∘ i)
    · rw [if_pos hinj]; linarith
    · rw [if_neg hinj]
      have : ∃ r r', r ≠ r' ∧ b (i r) = b (i r') := by
        by_contra hc
        push Not at hc
        exact hinj (fun r r' h => by by_contra hne; exact hc r r' hne h)
      obtain ⟨r, r', hne, hbr⟩ := this
      have hmod : (i r).val % T = (i r').val % T := by
        have := congrArg Fin.val hbr; simpa [hb] using this
      have hsub : ({(r, r'), (r', r)} : Finset (Fin k × Fin k)) ⊆ off := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [hoff, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact hne
        · exact fun h => hne h.symm
      have h2 : (2:ℝ) ≤ ∑ x ∈ off, (if (i x.1).val % T = (i x.2).val % T then (1:ℝ) else 0) := by
        calc (2:ℝ) = ∑ x ∈ ({(r, r'), (r', r)} : Finset (Fin k × Fin k)),
              (if (i x.1).val % T = (i x.2).val % T then (1:ℝ) else 0) := by
              rw [Finset.sum_pair (by simp [Prod.ext_iff, hne])]
              simp [hmod]; norm_num
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun x _ _ => by split_ifs <;> norm_num)
      linarith [(hP (u ∘ i) (φ ∘ i)).2]
  have hm := mean_mono' _ _ hpt
  rw [mean_add, mean_smul, mean_sum] at hm
  have hpairs : ∑ x ∈ off, mean (fun i : Fin k → Fin N =>
      if (i x.1).val % T = (i x.2).val % T then (1:ℝ) else 0) ≤ (off.card : ℝ) * (1/T + 1/N) := by
    calc _ ≤ ∑ _x ∈ off, (1/(T:ℝ) + 1/N) := Finset.sum_le_sum (fun x hx =>
            pair_mean hT hN x.1 x.2 (by simpa [hoff] using hx))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (off.card : ℝ) ≤ (k:ℝ)^2 := by
    have : off.card ≤ k^2 := by
      calc off.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_le_univ _
        _ = k^2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
    exact_mod_cast this
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have e1 : (k:ℝ)^2 / (2 * T) + (k:ℝ)^2 / (2 * N) = (1/2) * ((k:ℝ)^2 * (1/T + 1/N)) := by
    ring
  have hpos : 0 ≤ 1/(T:ℝ) + 1/N := by positivity
  have h3 := mul_le_mul_of_nonneg_right hcard hpos
  have h4 : (1/2:ℝ) * ∑ x ∈ off, mean (fun i : Fin k → Fin N =>
      if (i x.1).val % T = (i x.2).val % T then (1:ℝ) else 0) ≤ (1/2) * ((k:ℝ)^2 * (1/T + 1/N)) := by
    apply mul_le_mul_of_nonneg_left (hpairs.trans h3); norm_num
  linarith

end G4I

open G4I in
theorem solution {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    (k N T σ : ℕ) (hk : 1 ≤ k) (hT : 2 ≤ T) (hTN : T ≤ N) (hσ : 1 ≤ σ)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (hP0 : ∀ v ζ, ¬ Function.Injective v → P v ζ = 0)
    (O : ℝ) (hO : ∀ φ : X → A, mean (fun v : Fin k → X => P v (φ ∘ v)) ≤ O)
    (ψ : (Fin N → X) → Fin N → A) (ε t : ℝ) (hε : 0 < ε) (ht : 0 < t) :
    mean (fun u : Fin N → X => mean (fun i : Fin k → Fin N => P (u ∘ i) (ψ u ∘ i))) ≤
      O + (k:ℝ) ^ 2 / T + 2 * k * (ε + (k:ℝ) ^ 2 / σ) +
        2 * N * Fintype.card A * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) +
        2 * (k:ℝ) ^ 2 / N + t +
        (Fintype.card A : ℝ) ^ (T * σ) * Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) +
        k * T * σ / N := by
  have hT0 : 0 < T := by omega
  have hN : 0 < N := by omega
  obtain ⟨y, hy, Φ, sel, hS⟩ :=
    TestingEstimation.Dense.FF.structure_seed k N T σ hk hT hTN hσ P hP ε hε ψ
  set b : Fin N → Fin T := fun p => ⟨p.val % T, Nat.mod_lt _ hT0⟩ with hb
  set vb : (Fin N → X) → (Fin N → A) → ℝ := fun u φ =>
      mean (fun i : Fin k → Fin N =>
        if Function.Injective (b ∘ i) then P (u ∘ i) (φ ∘ i) else 0) with hvb
  set ext : (Fin N → X) → Fin N → A :=
    fun u p => Φ (fun t r => u (y t r)) (sel u) (b p) (u p) with hext
  have hS' : mean (fun u => vb u (ψ u) - vb u (ext u)) ≤
      2 * k * (ε + (k:ℝ) ^ 2 / σ) +
        2 * N * Fintype.card A * Real.exp (-2 * ε ^ 2 * σ / (k:ℝ) ^ 2) := hS

  have hF := TestingEstimation.Dense.FF.family_union_bound (J := Fin T → Fin σ → A) k N T hN P hP hP0 O hO
    (Finset.univ.image (fun x : Fin T × Fin σ => y x.1 x.2)) b
    (fun u => Φ (fun t r => u (y t r)))
    (fun u u' h => by
      have : (fun t r => u (y t r)) = (fun t r => u' (y t r)) := by
        funext t r; exact h _ (Finset.mem_image.2 ⟨(t, r), Finset.mem_univ _, rfl⟩)
      simp only [this]) sel t ht
  have hJ : (Fintype.card (Fin T → Fin σ → A) : ℝ) = (Fintype.card A : ℝ) ^ (T * σ) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← pow_mul, mul_comm]
  have hD : ((Finset.univ.image (fun x : Fin T × Fin σ => y x.1 x.2)).card : ℝ) ≤ T * σ := by
    have : (Finset.univ.image (fun x : Fin T × Fin σ => y x.1 x.2)).card ≤ T * σ := by
      calc _ ≤ (Finset.univ : Finset (Fin T × Fin σ)).card := Finset.card_image_le
        _ = T * σ := by simp
    exact_mod_cast this
  rw [hJ] at hF

  have hU : ∀ u, mean (fun i : Fin k → Fin N => P (u ∘ i) (ψ u ∘ i)) ≤
      vb u (ψ u) + (k:ℝ)^2 / (2 * T) + (k:ℝ)^2 / (2 * N) :=
    fun u => unbalanced k N T hT0 hN P hP u (ψ u)
  have hvbext : ∀ u, vb u (ext u) ≤
      mean (fun i : Fin k → Fin N => P (u ∘ i) (fun r => Φ (fun t r => u (y t r)) (sel u) (b (i r)) (u (i r)))) := by
    intro u
    apply mean_mono'
    intro i
    split_ifs
    · exact le_refl _
    · exact (hP _ _).1
  have h1 := mean_mono' _ _ hU
  have h2 := mean_mono' _ _ hvbext
  have e1 : mean (fun u : Fin N → X => vb u (ψ u) + (k:ℝ)^2 / (2 * T) + (k:ℝ)^2 / (2 * N)) =
      mean (fun u => vb u (ψ u) - vb u (ext u)) + mean (fun u => vb u (ext u)) +
        (k:ℝ)^2 / (2 * T) + (k:ℝ)^2 / (2 * N) := by
    rw [mean_add, mean_add, mean_const, mean_const, mean_sub]; ring
  rw [e1] at h1
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT0
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hk2 : 0 ≤ (k:ℝ)^2 := by positivity
  have a1 : (k:ℝ)^2 / (2 * T) ≤ (k:ℝ)^2 / T := by
    apply div_le_div_of_nonneg_left hk2 hTpos; linarith
  have a2 : (k:ℝ)^2 / N + (k:ℝ)^2 / (2 * N) ≤ 2 * (k:ℝ)^2 / N := by
    have : (k:ℝ)^2 / (2 * N) ≤ (k:ℝ)^2 / N := div_le_div_of_nonneg_left hk2 hNpos (by linarith)
    have e : 2 * (k:ℝ)^2 / N = (k:ℝ)^2 / N + (k:ℝ)^2 / N := by ring
    rw [e]; linarith
  have a3 : (k:ℝ) * ((Finset.univ.image (fun x : Fin T × Fin σ => y x.1 x.2)).card : ℝ) / N ≤
      k * T * σ / N := by
    apply div_le_div_of_nonneg_right _ hNpos.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
  linarith
