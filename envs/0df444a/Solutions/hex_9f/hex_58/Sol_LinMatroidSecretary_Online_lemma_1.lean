-- Prove2me | solution 1 for LinMatroidSecretary.Online.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:59:31.329462+00:00
-- url     : https://prove2.me/submissions/eb190ef1-7b10-43ff-8bdd-e4603adf2a8d

import Mathlib
import Definitions.hex_7b.hex_62.Def_LinMatroidSecretary_Online_DimensionLP

open LinMatroidSecretary.Online

namespace ALGl1

variable {F : Type*} [Field F] {d : ℕ}

theorem expect_eq (ν : Dist F d) (f : Submodule F (Fin d → F) → ℝ) :
    expect ν f = Finsupp.linearCombination ℝ f ν := by
  simp [expect, Finsupp.linearCombination_apply]

theorem expect_muY {ι : Type*} [Fintype ι] [LinearOrder ι] (v : ι → Fin d → F) (Y : Finset ι)
    (μ : ι → Dist F d) (p : ι → Submodule F (Fin d → F) → ℝ)
    (f : Submodule F (Fin d → F) → ℝ) :
    expect (muY v Y μ p) f = (Y.card : ℝ)⁻¹ * ∑ e ∈ Y, ∑ W ∈ (μ e).support,
      μ e W * ((1 - p e W) * f W + p e W * f (W ⊔ Submodule.span F {v e})) := by
  rw [expect_eq]
  unfold muY
  rw [map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl (fun W _ => ?_)
  rw [map_smul, map_add, map_smul, map_smul, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single]
  simp only [smul_eq_mul]
  ring

end ALGl1

theorem solution {F : Type*} [Field F] [Fintype F] {d : ℕ} {ι : Type*} [Fintype ι] [LinearOrder ι]
    (v : ι → Fin d → F) (Y : Finset ι) (k : ℕ) (hk : 1 ≤ k) (hkY : k < Y.card)
    (μ : ι → Dist F d) (hμ : ∀ e ∈ Y, IsDistOn (μ e) (spanOf v (Y.erase e)))
    (p : ι → Submodule F (Fin d → F) → ℝ)
    (hp : ∀ e ∈ Y, ∀ W ∈ (μ e).support, 0 ≤ p e W ∧ p e W ≤ 1) :
    (∀ L : Submodule F (Fin d → F),
      expect (muY v Y μ p) (fun U => dimInter U L) =
        (1 / (Y.card : ℝ)) * (((Y.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥L : ℝ) +
          gp v Y k μ p L)) ∧
    (∀ L : Submodule F (Fin d → F), DimIneqAt (muY v Y μ p) Y.card k L ↔ gp v Y k μ p L ≤ 0) ∧
    ((∀ L : Submodule F (Fin d → F), L ≤ spanOf v Y → gp v Y k μ p L ≤ 0) →
      DimInvariant (muY v Y μ p) Y.card k) := by
  have hipos : (0 : ℝ) < Y.card := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le k) hkY)
  have key : ∀ M : Submodule F (Fin d → F), gp v Y k μ p M =
      -((Y.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥M : ℝ) +
        ∑ e ∈ Y, ∑ W ∈ (μ e).support, μ e W * (dimInter W M + p e W * Delta v e W M) := by
    intro M
    unfold gp ue expect
    rw [add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold Finsupp.sum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun W _ => ?_)
    ring
  have c1 : ∀ L : Submodule F (Fin d → F),
      expect (muY v Y μ p) (fun U => dimInter U L) =
        (1 / (Y.card : ℝ)) * (((Y.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥L : ℝ) +
          gp v Y k μ p L) := by
    intro L
    rw [ALGl1.expect_muY, one_div, key]
    congr 1
    rw [← add_assoc, neg_mul, add_neg_cancel, zero_add]
    refine Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun W _ => ?_))
    unfold Delta
    ring
  have c2 : ∀ L : Submodule F (Fin d → F),
      DimIneqAt (muY v Y μ p) Y.card k L ↔ gp v Y k μ p L ≤ 0 := by
    intro L
    unfold DimIneqAt
    rw [c1 L]
    have h : (1 - (k : ℝ) / (Y.card : ℝ)) * (Module.finrank F ↥L : ℝ) =
        (1 / (Y.card : ℝ)) * (((Y.card : ℝ) - (k : ℝ)) * (Module.finrank F ↥L : ℝ)) := by
      field_simp
    rw [h]
    have hp' : (0 : ℝ) < 1 / (Y.card : ℝ) := by positivity
    constructor
    · intro hle
      have := (mul_le_mul_iff_of_pos_left hp').1 hle
      linarith
    · intro hg
      apply mul_le_mul_of_nonneg_left _ hp'.le
      linarith
  refine ⟨c1, c2, fun hall L => ?_⟩
  set S := spanOf v Y
  have hS : ∀ e ∈ Y, ∀ W ∈ (μ e).support, W ≤ S ∧ W ⊔ Submodule.span F {v e} ≤ S := by
    intro e he W hW
    have h1 : W ≤ S := le_trans ((hμ e he).2.2 W hW)
      (Submodule.span_mono (Set.image_mono (by simp)))
    refine ⟨h1, sup_le h1 ?_⟩
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨e, he, rfl⟩
  have hdi : ∀ Z : Submodule F (Fin d → F), Z ≤ S → dimInter Z L = dimInter Z (L ⊓ S) := by
    intro Z hZ
    unfold dimInter
    rw [← inf_assoc, inf_eq_left.2 (le_trans inf_le_left hZ)]
  have heq : expect (muY v Y μ p) (fun U => dimInter U L) =
      expect (muY v Y μ p) (fun U => dimInter U (L ⊓ S)) := by
    rw [ALGl1.expect_muY, ALGl1.expect_muY]
    congr 1
    refine Finset.sum_congr rfl (fun e he => Finset.sum_congr rfl (fun W hW => ?_))
    rw [hdi W (hS e he W hW).1, hdi _ (hS e he W hW).2]
  have h' := (c2 (L ⊓ S)).2 (hall _ inf_le_right)
  unfold DimIneqAt at h' ⊢
  rw [heq]
  refine le_trans h' (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact_mod_cast Submodule.finrank_mono inf_le_left
  · rw [sub_nonneg, div_le_one hipos]; exact_mod_cast hkY.le
