-- Prove2me | solution 1 for DelegUnique.inclusion_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:11:09.333712+00:00
-- url     : https://prove2.me/submissions/47a2464c-446e-4029-99c7-627f510c6829

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
namespace DelegUnique

/-- **Inclusion chain** (arXiv:2602.21470v1, Section 2, p. 9). `NE(G) ⊆ CE(G) ⊆ CCE(G) ⊆ IRCP(G)`,
and every product distribution `ν_1 × ⋯ × ν_n` in `CCE(G)` is a Nash equilibrium. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) :
    NE u ⊆ CE u ∧ CE u ⊆ CCE u ∧ CCE u ⊆ IRCP u ∧
      ∀ ν : ∀ i, A i → ℝ, IsMixedProfile ν → productDist ν ∈ CCE u → productDist ν ∈ NE u := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- NE ⊆ CE
    rintro μ ⟨ν, hν, rfl, hne⟩
    have hdist : IsDist (productDist ν) := by
      refine ⟨fun a => Finset.prod_nonneg fun i _ => (hν i).1 (a i), ?_⟩
      simp only [productDist]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => (hν i).2
    refine ⟨hdist, fun i r t => ?_⟩
    let g : A i → ℝ := fun b =>
      ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = r),
        (∏ j ∈ Finset.univ.erase i, ν j (a j)) * u i (Function.update a i b)
    have hfiber : ∀ s b : A i,
        ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = s),
          (∏ j ∈ Finset.univ.erase i, ν j (a j)) * u i (Function.update a i b) = g b := by
      intro s b
      refine Finset.sum_nbij (fun a => Function.update a i r) ?_ ?_ ?_ ?_
      · intro a _; simp [Finset.mem_filter]
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        ext j
        by_cases hj : j = i
        · subst hj; rw [ha₁, ha₂]
        · have := congr_fun heq j; simpa [Function.update_of_ne hj] using this
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨Function.update a i s, by simp [Finset.mem_filter], ?_⟩
        ext j
        by_cases hj : j = i
        · subst hj; simp [ha]
        · simp [Function.update_of_ne hj]
      · intro a _
        congr 1
        · refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · rw [Function.update_idem]
    have hdev : ∀ b : A i, devU u (productDist ν) i b = g b := by
      intro b
      simp only [devU, productDist]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      calc ∑ s : A i, ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = s),
              (∏ j, ν j (a j)) * u i (Function.update a i b)
          = ∑ s : A i, ν i s * ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = s),
              (∏ j ∈ Finset.univ.erase i, ν j (a j)) * u i (Function.update a i b) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha]; ring
        _ = ∑ s : A i, ν i s * g b := Finset.sum_congr rfl fun s _ => by rw [hfiber s b]
        _ = (∑ s : A i, ν i s) * g b := (Finset.sum_mul ..).symm
        _ = g b := by rw [(hν i).2, one_mul]
    have hexp : expU u (productDist ν) i = ∑ s : A i, ν i s * g s := by
      simp only [expU, productDist]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hfiber s s, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha, ← ha, Function.update_eq_self]
      ring
    have hgoal_eq : ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = r),
        productDist ν a * (u i a - u i (Function.update a i t)) = ν i r * (g r - g t) := by
      simp only [g, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [productDist]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ha, ← ha, Function.update_eq_self]
      ring
    rw [hgoal_eq]
    by_cases hr : ν i r = 0
    · rw [hr, zero_mul]
    · have hrpos : 0 < ν i r := lt_of_le_of_ne ((hν i).1 r) (Ne.symm hr)
      have hge_all : ∀ s, g s ≤ expU u (productDist ν) i := fun s => by
        rw [← hdev s]; exact hne i s
      have hgr_eq : g r = expU u (productDist ν) i := by
        by_contra hne_r
        have hlt_r : g r < expU u (productDist ν) i := lt_of_le_of_ne (hge_all r) hne_r
        have hsum_lt : ∑ s : A i, ν i s * g s < ∑ s : A i, ν i s * expU u (productDist ν) i :=
          Finset.sum_lt_sum (fun s _ => mul_le_mul_of_nonneg_left (hge_all s) ((hν i).1 s))
            ⟨r, Finset.mem_univ r, mul_lt_mul_of_pos_left hlt_r hrpos⟩
        rw [← Finset.sum_mul, (hν i).2, one_mul, ← hexp] at hsum_lt
        exact lt_irrefl _ hsum_lt
      exact mul_nonneg hrpos.le (by linarith [hge_all t])
  · -- CE ⊆ CCE
    rintro μ ⟨hμ, hce⟩
    refine ⟨hμ, fun i b => ?_⟩
    have hsum : 0 ≤ ∑ r : A i, ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => a i = r),
        μ a * (u i a - u i (Function.update a i b)) :=
      Finset.sum_nonneg fun r _ => hce i r b
    rw [Finset.sum_fiberwise_of_maps_to (g := fun a : ∀ j, A j => a i)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)] at hsum
    have hrew : ∑ a, μ a * (u i a - u i (Function.update a i b)) = expU u μ i - devU u μ i b := by
      simp only [expU, devU, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    linarith
  · -- CCE ⊆ IRCP
    rintro μ ⟨hμ, hcce⟩
    refine ⟨hμ, fun i ν c ⟨hν, hmix⟩ => ?_⟩
    calc c = ∑ a, μ a * c := by rw [← Finset.sum_mul, hμ.2, one_mul]
      _ ≤ ∑ a, μ a * mixedAgainst u i ν a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmix a) (hμ.1 a)
      _ = ∑ b, ν b * devU u μ i b := by
          simp only [mixedAgainst, devU, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ b, ν b * expU u μ i :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcce i b) (hν.1 b)
      _ = expU u μ i := by rw [← Finset.sum_mul, hν.2, one_mul]
  · -- productDist ν ∈ CCE u → productDist ν ∈ NE u
    intro ν hν hmem
    exact ⟨ν, hν, rfl, hmem.2⟩

end DelegUnique

