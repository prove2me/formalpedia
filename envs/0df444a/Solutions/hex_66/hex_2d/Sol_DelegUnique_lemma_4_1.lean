-- Prove2me | solution 1 for DelegUnique.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:11:16.985852+00:00
-- url     : https://prove2.me/submissions/82009bcb-de92-455f-957a-f94913028f85

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
namespace DelegUnique

/-- **Lemma 4.1** (arXiv:2602.21470v1, p. 17). A distribution `μ ∈ Δ(A)` belongs to `CCE(G)` if and
only if `μ ∈ IRCP(H)` for every game `H` strategically equivalent to `G`. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u : ι → (∀ i, A i) → ℝ) (μ : (∀ i, A i) → ℝ) (hμ : IsDist μ) :
    μ ∈ CCE u ↔ ∀ v : ι → (∀ i, A i) → ℝ, StratEquiv u v → μ ∈ IRCP v := by
  constructor
  · intro hcce v ⟨γ, β, hγ, hv⟩
    have hv_cce : μ ∈ CCE v := by
      refine ⟨hμ, fun i b => ?_⟩
      have hdiff : expU v μ i - devU v μ i b = γ i * (expU u μ i - devU u μ i b) := by
        simp only [expU, devU, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hupd : (fun j : {j : ι // j ≠ i} => Function.update a i b j.1) =
            (fun j : {j : ι // j ≠ i} => a j.1) := by
          ext j; exact Function.update_of_ne j.2 b a
        rw [hv i a, hv i (Function.update a i b), hupd]
        ring
      have hle := hcce.2 i b
      have hgi := hγ i
      nlinarith
    refine ⟨hμ, fun i ν c ⟨hν, hmix⟩ => ?_⟩
    calc c = ∑ a, μ a * c := by rw [← Finset.sum_mul, hμ.2, one_mul]
      _ ≤ ∑ a, μ a * mixedAgainst v i ν a :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hmix a) (hμ.1 a)
      _ = ∑ b, ν b * devU v μ i b := by
          simp only [mixedAgainst, devU, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ ≤ ∑ b, ν b * expU v μ i :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hv_cce.2 i b) (hν.1 b)
      _ = expU v μ i := by rw [← Finset.sum_mul, hν.2, one_mul]
  · intro h
    refine ⟨hμ, fun i b => ?_⟩
    let v : ι → (∀ j, A j) → ℝ :=
      fun j a => if hj : j = i then u i a - u i (Function.update a i b) else u j a
    have hstrat : StratEquiv u v := by
      refine ⟨fun _ => 1, fun j a_ =>
        if hj : j = i then - u i (fun k => if hk : k = i then hk ▸ b else a_ ⟨k, hj ▸ hk⟩) else 0,
        fun _ => zero_lt_one, ?_⟩
      intro j a
      dsimp only [v]
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceDIte, one_mul]
        have hfun : (fun k => if hk : k = j then hk ▸ b else a k) = Function.update a j b := by
          ext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
        rw [hfun]; ring
      · simp [hj]
    have hircp : μ ∈ IRCP v := h v hstrat
    have hguar : Guarantees v i (pureLottery b) 0 := by
      refine ⟨⟨fun x => by simp only [pureLottery]; split_ifs <;> norm_num, by simp [pureLottery]⟩, ?_⟩
      intro a
      simp only [mixedAgainst, pureLottery, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, v, ↓reduceDIte, Function.update_idem, sub_self, le_refl]
    have hle := hircp.2 i (pureLottery b) 0 hguar
    have hexp : expU v μ i = expU u μ i - devU u μ i b := by
      simp only [expU, devU, v, ↓reduceDIte, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    linarith

end DelegUnique

