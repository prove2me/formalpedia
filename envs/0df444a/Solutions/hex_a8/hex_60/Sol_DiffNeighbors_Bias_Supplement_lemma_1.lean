-- Prove2me | solution 1 for DiffNeighbors.Bias.Supplement.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:33:13.623084+00:00
-- url     : https://prove2.me/submissions/c357f54f-2996-4c0c-97f9-0c4d97788e83

import Mathlib
import Definitions.hex_00.hex_d8.Def_DiffNeighbors_Bias_Supplement_SmoothModel
import Definitions.hex_fa.hex_56.Def_DiffNeighbors_Bias_Supplement_BlockModel

open DiffNeighbors
open DiffNeighbors.Bias
open DiffNeighbors.Bias.Supplement

/-- Lemma 1, Appendix A.2, p. 28, in its two-sided form used on p. 29.
Any two disjoint subsets of N_i are allowed; the source clusters are the
special case S = C_j ∩ N_i, T = C_k ∩ N_i. Empty blocks are permitted.
Neighborhood interference is unnecessary for this assertion. -/
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph ι) [DecidableRel G.Adj] (f : ι → (ι → Bool) → ℝ)
    (g : ι → Bool → (ι → ℝ) → ℝ) (δ L : ℝ) (hδ : 0 < δ)
    (hg : SmoothInterference G f g δ L)
    (i : ι) (a : Bool) (z : ι → Bool) (S T : Finset ι)
    (hS : S ⊆ G.neighborFinset i) (hT : T ⊆ G.neighborFinset i)
    (hST : Disjoint S T) :
    |blockDiff (condOutcome f i a) S T z| ≤
      (S.card : ℝ) * (T.card : ℝ) * L * δ ^ 2 := by
        set B : Set (ι → ℝ) := interferenceBox δ with hB
        set C : ℝ := (S.card : ℝ) * (T.card : ℝ) * L * δ ^ 2 with hC
        set u : ι → ℝ := ∑ j ∈ S, δ • (Pi.single j (1:ℝ) : ι → ℝ) with hu
        set v : ι → ℝ := ∑ k ∈ T, δ • (Pi.single k (1:ℝ) : ι → ℝ) with hv
        set x0 : ι → ℝ := fun j => if j ∈ S ∨ j ∈ T then 0 else δ * DiffNeighbors.Bias.ind (z j) with hx0
        have hu' : ∀ j, u j = if j ∈ S then δ else 0 := by
          intro j
          simp [hu, Finset.sum_apply, Pi.single_apply]
        have hv' : ∀ j, v j = if j ∈ T then δ else 0 := by
          intro j
          simp [hv, Finset.sum_apply, Pi.single_apply]
        set P : ℝ → ℝ → (ι → ℝ) := fun s t => x0 + s • u + t • v with hP
        have hPj : ∀ s t j, P s t j = x0 j + s * u j + t * v j := by
          intro s t j; simp [hP]
        have hmem : ∀ s t, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 → P s t ∈ B := by
          intro s t hs ht
          simp only [hB, interferenceBox, Set.mem_Icc]
          constructor
          · intro j
            rw [hPj, hu' j, hv' j, hx0]
            by_cases h1 : j ∈ S
            · have h2 : j ∉ T := Finset.disjoint_left.mp hST h1
              simp [h1, h2]; nlinarith [hs.1]
            · by_cases h2 : j ∈ T
              · simp [h1, h2]; nlinarith [ht.1]
              · simp [h1, h2, DiffNeighbors.Bias.ind]; split_ifs <;> linarith
          · intro j
            rw [hPj, hu' j, hv' j, hx0]
            by_cases h1 : j ∈ S
            · have h2 : j ∉ T := Finset.disjoint_left.mp hST h1
              simp [h1, h2]; nlinarith [hs.2]
            · by_cases h2 : j ∈ T
              · simp [h1, h2]; nlinarith [ht.2]
              · simp [h1, h2, DiffNeighbors.Bias.ind]; split_ifs <;> linarith
        have hD1 : ∀ y ∈ B, HasFDerivWithinAt (g i a) (fderivWithin ℝ (g i a) B y) B y :=
          fun y hy => (hg.2.1 i a y hy).hasFDerivWithinAt
        have hD2 : ∀ y ∈ B, HasFDerivWithinAt (fderivWithin ℝ (g i a) B)
            (fderivWithin ℝ (fderivWithin ℝ (g i a) B) B y) B y :=
          fun y hy => (hg.2.2.1 i a y hy).hasFDerivWithinAt
        have hbound : ∀ y ∈ B, ‖fderivWithin ℝ (fderivWithin ℝ (g i a) B) B y v u‖ ≤ C := by
          intro y hy
          set D := fderivWithin ℝ (fderivWithin ℝ (g i a) B) B y
          have e : D v u = ∑ k ∈ T, ∑ j ∈ S, δ ^ 2 * D (Pi.single k 1) (Pi.single j 1) := by
            simp only [hu, hv, map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
              ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro j _; ring
          rw [Real.norm_eq_abs, e]
          calc |∑ k ∈ T, ∑ j ∈ S, δ ^ 2 * D (Pi.single k 1) (Pi.single j 1)|
              ≤ ∑ k ∈ T, ∑ j ∈ S, |δ ^ 2 * D (Pi.single k 1) (Pi.single j 1)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                exact Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ T, ∑ j ∈ S, δ ^ 2 * L := by
                apply Finset.sum_le_sum; intro k hk; apply Finset.sum_le_sum; intro j hj
                rw [abs_mul, abs_of_pos (by positivity)]
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hj' : G.Adj i j := (G.mem_neighborFinset i j).mp (hS hj)
                have hk' : G.Adj i k := (G.mem_neighborFinset i k).mp (hT hk)
                have hne : j ≠ k := fun h => Finset.disjoint_left.mp hST hj (h ▸ hk)
                exact hg.2.2.2 i a y hy j k hj' hk' hne
            _ = C := by simp [hC]; ring
        have hpt : ∀ s t, HasDerivWithinAt (fun t => P s t) v (Set.Icc 0 1) t := by
          intro s t
          have := ((hasDerivAt_id t).smul_const v).const_add (x0 + s • u)
          simpa [hP] using this.hasDerivWithinAt
        have hps : ∀ s t, HasDerivWithinAt (fun s => P s t) u (Set.Icc 0 1) s := by
          intro s t
          have := ((hasDerivAt_id s).smul_const u).const_add x0
          have := this.add_const (t • v)
          simpa [hP] using this.hasDerivWithinAt
        have hchi : ∀ s ∈ Set.Icc (0:ℝ) 1,
            ‖fderivWithin ℝ (g i a) B (P s 1) u - fderivWithin ℝ (g i a) B (P s 0) u‖ ≤ C := by
          intro s hs
          have key := norm_image_sub_le_of_norm_deriv_le_segment'
            (f := fun t => fderivWithin ℝ (g i a) B (P s t) u)
            (f' := fun t => fderivWithin ℝ (fderivWithin ℝ (g i a) B) B (P s t) v u) (C := C)
            (a := 0) (b := 1) ?_ ?_ 1 (by simp)
          · simpa using key
          · intro t ht
            have h1 := (hD2 (P s t) (hmem s t hs ht)).comp_hasDerivWithinAt t (hpt s t)
              (fun t' ht' => hmem s t' hs ht')
            have h2 := h1.clm_apply (hasDerivWithinAt_const t (Set.Icc (0:ℝ) 1) u)
            simpa using h2
          · intro t ht
            exact hbound _ (hmem s t hs (Set.Ico_subset_Icc_self ht))
        have hpsi : ‖(g i a (P 1 1) - g i a (P 1 0)) - (g i a (P 0 1) - g i a (P 0 0))‖ ≤ C := by
          have key := norm_image_sub_le_of_norm_deriv_le_segment'
            (f := fun s => g i a (P s 1) - g i a (P s 0))
            (f' := fun s => fderivWithin ℝ (g i a) B (P s 1) u - fderivWithin ℝ (g i a) B (P s 0) u)
            (C := C) (a := 0) (b := 1) ?_ ?_ 1 (by simp)
          · simpa using key
          · intro s hs
            have h1 := (hD1 (P s 1) (hmem s 1 hs (by simp))).comp_hasDerivWithinAt s (hps s 1)
              (fun s' hs' => hmem s' 1 hs' (by simp))
            have h0 := (hD1 (P s 0) (hmem s 0 hs (by simp))).comp_hasDerivWithinAt s (hps s 0)
              (fun s' hs' => hmem s' 0 hs' (by simp))
            exact h1.sub h0
          · intro s hs
            exact hchi s (Set.Ico_subset_Icc_self hs)
        have hval : ∀ (b c : Bool), condOutcome f i a (setBlock T b (setBlock S c z)) =
            g i a (P (DiffNeighbors.Bias.ind c) (DiffNeighbors.Bias.ind b)) := by
          intro b c
          rw [hg.1 i a]
          congr 1
          funext j
          rw [hPj, hu' j, hv' j, hx0]
          simp only [setBlock]
          by_cases h1 : j ∈ S
          · have h2 : j ∉ T := Finset.disjoint_left.mp hST h1
            simp [h1, h2]; ring
          · by_cases h2 : j ∈ T
            · simp [h1, h2]; ring
            · simp [h1, h2]
        have : blockDiff (condOutcome f i a) S T z =
            (g i a (P 1 1) - g i a (P 1 0)) - (g i a (P 0 1) - g i a (P 0 0)) := by
          unfold blockDiff
          rw [hval, hval, hval, hval]
          simp [DiffNeighbors.Bias.ind]; ring
        rw [this, ← Real.norm_eq_abs]
        exact hpsi
