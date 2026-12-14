-- Prove2me | solution 1 for FastBestSubset.PSI.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:07.309317+00:00
-- url     : https://prove2.me/submissions/ef1e6c64-388c-4395-b623-64d0fe4fa85c

import Mathlib
import Definitions.hex_c7.hex_96.Def_FastBestSubset_CDSS_Setting

open Filter Topology FastBestSubset.CDSS

section
variable {n p : ℕ} (D : Data n p) (β : Fin p → ℝ)

-- Freeze the inactive coordinates at zero before taking the differential.
private lemma restricted_diff :
    DifferentiableAt ℝ (fun x => f D (U (supp β) x)) β := by
  have hu (j : Fin p) : DifferentiableAt ℝ (fun x => U (supp β) x j) β := by
    by_cases hj : j ∈ supp β
    · simp only [U, if_pos hj]
      fun_prop
    · simp only [U, if_neg hj]
      fun_prop
  have ha (j : Fin p) : DifferentiableAt ℝ (fun x => |U (supp β) x j|) β := by
    by_cases hj : β j = 0
    · simp only [U, supp, Finset.mem_filter, hj, ne_eq, not_true_eq_false, and_false,
        if_false, abs_zero]
      fun_prop
    · exact (hu j).abs (by simp [U, supp, hj])
  unfold f
  refine DifferentiableAt.add (DifferentiableAt.add ?_ ?_) ?_
  · refine differentiableAt_const _ |>.mul (DifferentiableAt.fun_sum fun r _ => ?_)
    exact ((differentiableAt_const _).sub (DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_const _).mul (hu j))).pow 2
  · exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun j _ => ha j)
  · exact (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun j _ => (hu j).pow 2)

private lemma support_persists (d : Fin p → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, supp β ⊆ supp (β + t • d) := by
  suffices h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ supp β, (β + t • d) i ≠ 0 by
    exact h.mono fun t ht i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i hi⟩
  rw [eventually_all_finset]
  intro i hi
  have hc : ContinuousAt (fun t : ℝ => (β + t • d) i) 0 := by fun_prop
  exact hc.eventually_ne (by simpa [supp] using hi)

variable {D β} {L : (Fin p → ℝ) →L[ℝ] ℝ}

private lemma active_partial
    (hL : HasFDerivAt (fun x => f D (U (supp β) x)) L β)
    {i : Fin p} (hi : i ∈ supp β) :
    HasDerivAt (fun t : ℝ => f D (Function.update β i t)) (L (Pi.single i 1)) (β i) := by
  refine (hL.comp_hasDerivAt_of_eq (β i) (hasDerivAt_update β i (β i))
    (Function.update_eq_self i β).symm).congr_of_eventuallyEq ?_
  apply Eventually.of_forall
  intro t
  change f D (Function.update β i t) = f D (U (supp β) (Function.update β i t))
  congr 1
  funext j
  by_cases hj : j ∈ supp β
  · simp [U, hj]
  · have hji : j ≠ i := by rintro rfl; contradiction
    have hj0 : β j = 0 := by simpa [supp] using hj
    simp [U, hj, hji, hj0]

private lemma active_direction
    (hL : HasFDerivAt (fun x => f D (U (supp β) x)) L β)
    {d : Fin p → ℝ} (hd : ∀ j, β j = 0 → d j = 0) :
    lowerDirDeriv (F D) β d = (L d : EReal) := by
  have hline : HasLineDerivAt ℝ (F D) (L d) β d := by
    have h := hL.hasLineDerivAt d
    unfold HasLineDerivAt at h ⊢
    refine (h.add_const (D.lam0 * (l0 β : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [support_persists β d] with t ht
    have hs : supp (β + t • d) ⊆ supp β := by
      intro j hj
      by_contra hn
      have hz : β j = 0 := by simpa [supp] using hn
      simp [supp, hz, hd j hz] at hj
    have hcard : l0 (β + t • d) = l0 β :=
      congrArg Finset.card (Finset.Subset.antisymm hs ht)
    have hu : U (supp β) (β + t • d) = β + t • d := by
      funext j
      by_cases hj : β j = 0
      · simp [U, supp, hj, hd j hj]
      · simp [U, supp, hj]
    simp only [F, hcard, hu]
  have hq : Tendsto (fun t : ℝ => (F D (β + t • d) - F D β) / t) (𝓝[>] 0) (𝓝 (L d)) := by
    simpa only [smul_eq_mul, div_eq_inv_mul] using hline.tendsto_slope_zero_right
  exact ((continuous_coe_real_ereal.tendsto _).comp hq).liminf_eq

private lemma entering_direction (hlam0 : 0 < D.lam0) {d : Fin p → ℝ}
    (hd : ¬ ∀ j, β j = 0 → d j = 0) :
    (0 : EReal) ≤ lowerDirDeriv (F D) β d := by
  push Not at hd
  obtain ⟨i, hi, hdi⟩ := hd
  have hc : ContinuousAt (fun t : ℝ => f D (β + t • d)) 0 := by
    unfold f
    fun_prop
  have hf : ∀ᶠ t : ℝ in 𝓝 0, f D β - D.lam0 < f D (β + t • d) :=
    hc.eventually (lt_mem_nhds (by simpa using sub_lt_self (f D β) hlam0))
  unfold lowerDirDeriv
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [(support_persists β d).filter_mono nhdsWithin_le_nhds,
    hf.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hs ht htpos
  change 0 < t at htpos
  have hstrict : supp β ⊂ supp (β + t • d) := by
    refine (Finset.ssubset_iff_of_subset hs).mpr ⟨i, ?_, ?_⟩
    · simp [supp, hi, htpos.ne', hdi]
    · simp [supp, hi]
  have hn : (l0 β : ℝ) + 1 ≤ l0 (β + t • d) := by
    exact_mod_cast Nat.succ_le_of_lt (show l0 β < l0 (β + t • d) from
      Finset.card_lt_card hstrict)
  apply EReal.coe_nonneg.mpr
  apply div_nonneg _ htpos.le
  unfold F
  linarith only [ht, mul_le_mul_of_nonneg_left hn hlam0.le]

end

theorem solution {n p : ℕ} (D : FastBestSubset.CDSS.Data n p) (hX : ∀ j, ∑ r, D.X r j ^ 2 = 1)
    (hlam0 : 0 < D.lam0) (hlam1 : 0 ≤ D.lam1) (hlam2 : 0 ≤ D.lam2) (β : Fin p → ℝ) :
    FastBestSubset.CDSS.IsStationary D β ↔
      ∀ i ∈ FastBestSubset.CDSS.supp β, HasDerivAt (fun t : ℝ => FastBestSubset.CDSS.f D (Function.update β i t)) 0 (β i) := by
  let L := fderiv ℝ (fun x => f D (U (supp β) x)) β
  have hL : HasFDerivAt (fun x => f D (U (supp β) x)) L β :=
    (restricted_diff D β).hasFDerivAt
  constructor
  · intro h i hi
    have hi0 : β i ≠ 0 := by simpa [supp] using hi
    have he : ∀ j, β j = 0 → (Pi.single i (1 : ℝ) : Fin p → ℝ) j = 0 := by
      intro j hj
      exact Pi.single_eq_of_ne (show j ≠ i by rintro rfl; contradiction) _
    have hp := h (Pi.single i 1)
    have hm := h (-(Pi.single i 1))
    rw [active_direction hL he, EReal.coe_nonneg] at hp
    rw [active_direction hL (d := -(Pi.single i 1)) (by
      intro j hj
      simp [he j hj]), EReal.coe_nonneg, map_neg, neg_nonneg] at hm
    exact (le_antisymm hm hp) ▸ active_partial hL hi
  · intro h d
    by_cases hd : ∀ j, β j = 0 → d j = 0
    · rw [active_direction hL hd, EReal.coe_nonneg]
      have hsum : ∑ i, d i • (Pi.single i (1 : ℝ) : Fin p → ℝ) = d := by
        funext j
        simp only [Finset.sum_apply, ← Pi.single_smul', smul_eq_mul, mul_one,
          Fintype.sum_pi_single]
      have hz : L d = 0 := by
        rw [← hsum, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul]
        by_cases hi : i ∈ supp β
        · rw [(active_partial hL hi).unique (h i hi), smul_zero]
        · rw [hd i (by simpa [supp] using hi), zero_smul]
      exact hz.ge
    · exact entering_direction hlam0 hd
