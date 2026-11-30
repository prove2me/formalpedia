-- Prove2me | solution 1 for GirthBethe.Sharp.averaged_good_vertex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:22:26.775013+00:00
-- url     : https://prove2.me/submissions/6a741db9-91d5-4e5d-9b24-99fa5319e9e2

import Theorems.hex_5b.hex_55.Thm_GirthBethe_Sharp_girth_estimate
import Theorems.hex_9e.hex_d6.Thm_GirthBethe_Sharp_permutation_estimate
import Theorems.hex_c9.hex_f3.Thm_GirthBethe_Sharp_matchZ_law_bridge
import Definitions.hex_93.hex_6b.Def_GirthBethe_Sharp_MatchingLaw

open Finset GirthBethe.Sharp

namespace GBx_INF2

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

lemma localBethe_eq {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    localBethe q = ∑ i, (Real.negMulLog (q i) + (1 - q i) * Real.log (1 - q i)) := by
  unfold localBethe shannon compEntropy FuchsThesis.Types.entropy
  rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring

lemma sum_vertex_edge (E : Finset (L × R)) (f : Edge E → ℝ) :
    ∑ v : L ⊕ R, ∑ e : IncEdge E v, f e.1 = 2 * ∑ e : Edge E, f e := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ u : L, ∑ e : IncEdge E (Sum.inl u), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.1) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.1 = u)
      (by intro x; simp [Inc]) f).symm
  have h2 : ∑ w : R, ∑ e : IncEdge E (Sum.inr w), f e.1 = ∑ e, f e := by
    rw [← Finset.sum_fiberwise univ (fun e : Edge E => e.1.2) f]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (Finset.sum_subtype (univ.filter fun e : Edge E => e.1.2 = u)
      (by intro x; simp [Inc]) f).symm
  rw [h1, h2]; ring

lemma betheEntropy_eq (E : Finset (L × R)) (p : Edge E → ℝ) :
    betheEntropy E p = (1 / 2) * ∑ v, localBethe (localVec p v) := by
  simp only [localBethe_eq, localVec]
  rw [sum_vertex_edge E (fun e => Real.negMulLog (p e) + (1 - p e) * Real.log (1 - p e))]
  unfold betheEntropy
  rw [← mul_assoc]; norm_num
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Real.negMulLog]

lemma phi_eq (g : ℕ) (hg : (g : ℝ) ≠ 0) (E : Finset (L × R)) (p : Edge E → ℝ) :
    phi g E p = phi0 g E p + (1 / (g : ℝ)) * ∑ v, gammaFun (localVec p v) := by
  unfold phi phi0
  rw [betheEntropy_eq]
  simp only [localBethe, gammaFun, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  field_simp
  ring


lemma gap_eq (E : Finset (L × R)) (g : ℕ) (hg : (g : ℝ) ≠ 0) (μ : PerfMatching E → ℝ)
    (u : L) (w0 : R) :
    gap g μ u = (phi0 g E (edgeMarg μ) - ∑ w, law μ (matchX u) w * phi0 g E (condMarg μ u w) -
        shannon (law μ (matchX u))) +
      (1 / (g : ℝ)) * ∑ v, infoGain gammaFun μ (matchZ v) (matchX u) := by
  have hb1 : ∀ v, law μ (matchZ v) = localVec (edgeMarg μ) v :=
    fun v => (matchZ_law_bridge E μ v u w0).1
  have hb2 : ∀ v w, condLaw μ (matchZ v) (matchX u) w = localVec (condMarg μ u w) v :=
    fun v w => (matchZ_law_bridge E μ v u w).2
  unfold gap infoGain
  simp only [hb1, hb2]
  rw [phi_eq g hg]
  simp only [phi_eq g hg, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset R)) (t := (univ : Finset (L ⊕ R)))]
  ring_nf
  simp only [Finset.mul_sum]
  ring_nf

end GBx_INF2

open GBx_INF2 in
theorem solution {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (E : Finset (L × R))
    (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g) (hgirth : (g : ℕ∞) ≤ (toGraph E).egirth)
    (hn : 1 ≤ Fintype.card L)
    (μ : PerfMatching E → ℝ) (hμ : μ ∈ stdSimplex ℝ (PerfMatching E)) :
    0 ≤ ∑ u, gap g μ u ∧ ∃ u, 0 ≤ gap g μ u := by
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hg0 : (g : ℝ) ≠ 0 := hgpos.ne'
  obtain ⟨σ0, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ σ, μ σ ≠ 0 by rw [hμ.2]; exact one_ne_zero)
  obtain ⟨u0⟩ : Nonempty L := Fintype.card_pos_iff.mp hn
  have key : 0 ≤ ∑ u, gap g μ u := by
    simp only [gap_eq E g hg0 μ _ (σ0.1 u0)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := fun u => girth_estimate E g hg hg4 hgirth μ hμ u
    have h2 := permutation_estimate E μ hμ
    have h3 : ∑ u, -(2 / (g : ℝ)) * localBethe (localVec (edgeMarg μ) (Sum.inl u)) ≤
        ∑ u, (phi0 g E (edgeMarg μ) - ∑ w, law μ (matchX u) w * phi0 g E (condMarg μ u w) -
          shannon (law μ (matchX u))) := Finset.sum_le_sum fun u _ => h1 u
    rw [← Finset.mul_sum] at h3
    have h4 : (1 / (g : ℝ)) * (2 * ∑ u : L, localBethe (localVec (edgeMarg μ) (Sum.inl u))) ≤
        (1 / (g : ℝ)) * ∑ u : L, ∑ v : L ⊕ R, infoGain gammaFun μ (matchZ v) (matchX u) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have : -(2 / (g : ℝ)) * ∑ u : L, localBethe (localVec (edgeMarg μ) (Sum.inl u)) +
        (1 / (g : ℝ)) * (2 * ∑ u : L, localBethe (localVec (edgeMarg μ) (Sum.inl u))) = 0 := by
      ring
    linarith
  refine ⟨key, ?_⟩
  by_contra hcon
  push Not at hcon
  have : ∑ u, gap g μ u < ∑ _u : L, (0 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty ⟨u0, Finset.mem_univ _⟩ fun u _ => hcon u
  simp at this
  linarith
