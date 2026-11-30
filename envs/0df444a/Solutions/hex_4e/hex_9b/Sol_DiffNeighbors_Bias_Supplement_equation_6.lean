-- Prove2me | solution 1 for DiffNeighbors.Bias.Supplement.equation_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:02.428466+00:00
-- url     : https://prove2.me/submissions/59444b3a-1be3-4ffe-a097-73e98f2ec7ec

import Mathlib
import Definitions.hex_00.hex_d8.Def_DiffNeighbors_Bias_Supplement_SmoothModel

open DiffNeighbors
open DiffNeighbors.Bias
open DiffNeighbors.Bias.Supplement

/-- Equation (6), p. 9: the mixed finite-difference bound under Assumption 2.
Only distinct neighbours are constrained by Assumption 2. Neighborhood
interference is unnecessary for this local assertion and is omitted. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) (f : ι → (ι → Bool) → ℝ)
    (g : ι → Bool → (ι → ℝ) → ℝ) (δ L : ℝ) (hδ : 0 < δ)
    (hg : SmoothInterference G f g δ L)
    (i : ι) (a : Bool) (z : ι → Bool) (j k : ι)
    (hj : G.Adj i j) (hk : G.Adj i k) (hjk : j ≠ k) :
    |secondDiff (condOutcome f i a) j k z| ≤ L * δ ^ 2 := by
      obtain ⟨hrep, hd1, hd2, hbound⟩ := hg
      set B : Set (ι → ℝ) := interferenceBox δ with hB
      set D := fderivWithin ℝ (g i a) B with hD
      set D2 := fderivWithin ℝ D B with hD2
      set ej : ι → ℝ := Pi.single j 1 with hej
      set ek : ι → ℝ := Pi.single k 1 with hek
      set x0 : ι → ℝ := fun l => δ * ind (Function.update (Function.update z j false) k false l)
        with hx0
      have hx0j : x0 j = 0 := by
        simp [x0, Function.update_apply, hjk, ind]
      have hx0k : x0 k = 0 := by
        simp [x0, Function.update_apply, ind]
      have hx0mem : ∀ l, 0 ≤ x0 l ∧ x0 l ≤ δ := by
        intro l
        simp only [x0, ind]
        split_ifs <;> constructor <;> linarith
      set P : ℝ → ℝ → (ι → ℝ) := fun s t => x0 + s • ej + t • ek with hP
      have hPmem : ∀ s ∈ Set.Icc (0:ℝ) δ, ∀ t ∈ Set.Icc (0:ℝ) δ, P s t ∈ B := by
        intro s hs t ht
        simp only [B, interferenceBox, Set.mem_Icc]
        obtain ⟨hs0, hs1⟩ := hs
        obtain ⟨ht0, ht1⟩ := ht
        refine ⟨fun l => ?_, fun l => ?_⟩
        · simp only [P, ej, ek, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Pi.zero_apply]
          have := hx0mem l
          by_cases hl : l = j
          · subst hl; simp [hjk, hx0j]; exact hs0
          · by_cases hl' : l = k
            · subst hl'; simp [hl, hx0k]; exact ht0
            · simp [hl, hl']; linarith
        · simp only [P, ej, ek, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          have := hx0mem l
          by_cases hl : l = j
          · subst hl; simp [hjk, hx0j]; exact hs1
          · by_cases hl' : l = k
            · subst hl'; simp [hl, hx0k]; exact ht1
            · simp [hl, hl']; linarith
      have hpt : ∀ b c : Bool, (fun l => δ * ind (Function.update (Function.update z j b) k c l))
          = P (δ * ind b) (δ * ind c) := by
        intro b c
        funext l
        simp only [P, ej, ek, x0, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        by_cases hl : l = k
        · subst hl; simp [Function.update_apply, hjk.symm, ind]
        · by_cases hl' : l = j
          · subst hl'; simp [Function.update_apply, hjk, ind]
          · simp [Function.update_apply, hl, hl']
      have hsd : secondDiff (condOutcome f i a) j k z
          = (g i a (P δ δ) - g i a (P δ 0)) - (g i a (P 0 δ) - g i a (P 0 0)) := by
        simp only [secondDiff, hrep, hpt]
        simp only [ind, if_true, mul_one, Bool.false_eq_true, if_false, mul_zero]
        ring
      -- inner estimate
      have hψ : ∀ s ∈ Set.Icc (0:ℝ) δ, ‖D (P s δ) ej - D (P s 0) ej‖ ≤ L * δ := by
        intro s hs
        have hderiv : ∀ t ∈ Set.Icc (0:ℝ) δ,
            HasDerivWithinAt (fun t => D (P s t) ej) (D2 (P s t) ek ej) (Set.Icc 0 δ) t := by
          intro t ht
          have h1 : HasFDerivWithinAt D (D2 (P s t)) B (P s t) :=
            (hd2 i a _ (hPmem s hs t ht)).hasFDerivWithinAt
          have h2 : HasDerivWithinAt (fun t => P s t) ek (Set.Icc 0 δ) t := by
            have := ((hasDerivAt_id t).smul_const ek).const_add (x0 + s • ej)
            simpa [P, add_assoc] using this.hasDerivWithinAt
          have h3 := h1.comp_hasDerivWithinAt t h2 (fun t' ht' => hPmem s hs t' ht')
          have h4 := (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp_hasDerivWithinAt t h3
          exact h4
        have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv (C := L)
          (fun t ht => by
            rw [Real.norm_eq_abs]
            exact hbound i a _ (hPmem s hs t (Set.Ico_subset_Icc_self ht)) j k hj hk hjk)
          δ ⟨hδ.le, le_rfl⟩
        simpa using this
      have hderivφ : ∀ s ∈ Set.Icc (0:ℝ) δ,
          HasDerivWithinAt (fun s => g i a (P s δ) - g i a (P s 0))
            (D (P s δ) ej - D (P s 0) ej) (Set.Icc 0 δ) s := by
        intro s hs
        have hline : ∀ t ∈ Set.Icc (0:ℝ) δ, HasDerivWithinAt (fun s => P s t) ej (Set.Icc 0 δ) s := by
          intro t ht
          have := (((hasDerivAt_id s).smul_const ej).const_add x0).add_const (t • ek)
          simpa [P] using this.hasDerivWithinAt
        have hA : ∀ t ∈ Set.Icc (0:ℝ) δ, HasDerivWithinAt (fun s => g i a (P s t)) (D (P s t) ej)
            (Set.Icc 0 δ) s := by
          intro t ht
          have h1 : HasFDerivWithinAt (g i a) (D (P s t)) B (P s t) :=
            (hd1 i a _ (hPmem s hs t ht)).hasFDerivWithinAt
          exact h1.comp_hasDerivWithinAt s (hline t ht) (fun s' hs' => hPmem s' hs' t ht)
        exact (hA δ ⟨hδ.le, le_rfl⟩).sub (hA 0 ⟨le_rfl, hδ.le⟩)
      have := norm_image_sub_le_of_norm_deriv_le_segment' hderivφ (C := L * δ)
        (fun s hs => hψ s (Set.Ico_subset_Icc_self hs)) δ ⟨hδ.le, le_rfl⟩
      rw [hsd, ← Real.norm_eq_abs]
      calc _ = ‖(g i a (P δ δ) - g i a (P δ 0)) - (g i a (P 0 δ) - g i a (P 0 0))‖ := rfl
        _ ≤ L * δ * (δ - 0) := this
        _ = L * δ ^ 2 := by ring
