-- Prove2me | solution 1 for P06GuardIdealTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:18:01.047663+00:00
-- url     : https://prove2.me/submissions/124dc879-fd64-4a31-a64c-560da5f4831d

import Definitions.hex_55.hex_cd.Def_P06GuardIdeal

namespace P06GuardIdeal
open Polynomial
variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]

private theorem padded (g u : I → R) (a : I → ℕ) (q : R[X]) :
    (∑ i, pad u a q i * (C (g i) * q ^ a i)) =
    C (∑ i, u i * g i) * q ^ Finset.univ.sup a := by
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [pad, map_mul, mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel (Finset.le_sup hi)]

private theorem split_slots (g : I → R) (h : J → R) (a : I → ℕ) (b : J → ℕ)
    (w : I ⊕ J → R[X]) :
    (∑ s, w s * slots g h a b s) =
    (∑ i, w (.inl i) * (C (g i) * X ^ a i)) +
    (∑ j, w (.inr j) * (C (h j) * (1-X) ^ b j)) := by
  rw [Fintype.sum_sum_type]
  rfl
end P06GuardIdeal

open P06GuardIdeal Polynomial
theorem solution : ∀ {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
    (g : I → R) (h : J → R) (a : I → ℕ) (b : J → ℕ),
    (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    P06GuardIdeal.elim g h a b = Ideal.span (Set.range g) ⊓ Ideal.span (Set.range h) ∧
    ∃ U V : Polynomial R, ∀ (c : R) (u : I → R) (v : J → R),
      (∑ i, u i * g i) = c → (∑ j, v j * h j) = c →
      P06GuardIdeal.lift a b u v U V (fun _ => 0) = 0 ∧
      P06GuardIdeal.lift a b u v U V (P06GuardIdeal.slots g h a b) = Polynomial.C c := by
  intro R I J _ _ _ g h a b ha hb
  have cp : IsCoprime (X : R[X]) (1-X) := ⟨1, 1, by ring⟩
  obtain ⟨U,V,hUV⟩ := cp.pow (m := Finset.univ.sup a) (n := Finset.univ.sup b)
  have effective (c : R) (u : I → R) (v : J → R)
      (hu : (∑ i, u i * g i) = c) (hv : (∑ j, v j * h j) = c) :
      P06GuardIdeal.lift a b u v U V (slots g h a b) = C c := by
    simp only [P06GuardIdeal.lift, slots, padded, hu, hv]
    calc
      _ = C c * (U * X ^ Finset.univ.sup a + V * (1 - X) ^ Finset.univ.sup b) := by ring
      _ = C c := by rw [hUV, mul_one]
  refine ⟨?_, U, V, fun c u v hu hv => ⟨by simp [P06GuardIdeal.lift],effective c u v hu hv⟩⟩
  ext c
  rw [P06GuardIdeal.elim, Ideal.mem_comap, Ideal.mem_inf]
  simp only [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨w,hw⟩
    rw [split_slots] at hw
    have h0 := congrArg (Polynomial.eval (0:R)) hw
    have h1 := congrArg (Polynomial.eval (1:R)) hw
    have na : ∀ i, a i ≠ 0 := fun i => (ha i).ne'
    have nb : ∀ j, b j ≠ 0 := fun j => (hb j).ne'
    constructor
    · refine ⟨fun i => (w (.inl i)).eval 1, ?_⟩
      simpa [eval_finsetSum, eval_mul, eval_pow, nb] using h1
    · refine ⟨fun j => (w (.inr j)).eval 0, ?_⟩
      simpa [eval_finsetSum, eval_mul, eval_pow, na] using h0
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    refine ⟨Sum.elim (fun i => U * pad u a X i) (fun j => V * pad v b (1 - X) j), ?_⟩
    rw [split_slots]
    simpa only [P06GuardIdeal.lift, slots, Finset.mul_sum, mul_assoc, Sum.elim_inl, Sum.elim_inr]
      using effective c u v hu hv
