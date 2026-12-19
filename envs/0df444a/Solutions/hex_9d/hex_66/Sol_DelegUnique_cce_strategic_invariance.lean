-- Prove2me | solution 1 for DelegUnique.cce_strategic_invariance
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T15:09:29.5877+00:00
-- url     : https://prove2.me/submissions/e09b5966-31a0-46c5-8917-08560725e886

import Mathlib
import Definitions.hex_39.hex_1b.Def_DelegUnique_CCE
import Definitions.hex_b6.hex_34.Def_DelegUnique_IsEnforcementGame
namespace DelegUnique

/-- **CCE is invariant under strategic equivalence** (arXiv:2602.21470v1, Section 4, p. 16). If
`v_i(a_i, a_{-i}) = γ_i (u_i(a_i, a_{-i}) + β_i(a_{-i}))` with `γ_i > 0`, then `CCE(G) = CCE(H)`. -/
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (hA : ∀ i, 2 ≤ Fintype.card (A i))
    (u v : ι → (∀ i, A i) → ℝ) (h : StratEquiv u v) : CCE u = CCE v := by
  rcases h with ⟨γ, β, hγ, hv⟩
  have hdiff : ∀ (μ : (∀ i, A i) → ℝ) (i : ι) (b : A i),
      expU v μ i - devU v μ i b = γ i * (expU u μ i - devU u μ i b) := by
    intro μ i b
    simp only [expU, devU, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hupd : (fun j : {j : ι // j ≠ i} => Function.update a i b j.1) = (fun j : {j : ι // j ≠ i} => a j.1) := by
      ext j; exact Function.update_of_ne j.2 b a
    rw [hv i a, hv i (Function.update a i b), hupd]
    ring
  ext μ
  simp only [CCE, Set.mem_setOf_eq]
  refine and_congr_right fun _ => forall₂_congr fun i b => ?_
  have hd := hdiff μ i b
  have hgi := hγ i
  constructor <;> intro hle <;> nlinarith

end DelegUnique

