-- Prove2me | solution 1 for CrowdLastMile.first_constraints_iff
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-27T09:14:01.77592+00:00
-- url     : https://prove2.me/submissions/1708979e-27e4-4d5b-bf56-53a9acdb6565

import Mathlib
import Definitions.hex_cb.hex_3c.Def_CrowdLastMile_ClosedForms

open Finset

open CrowdLastMile

namespace P2MHole01_668ae211
/- Pulling a factor `1/P` out of a sum: `∑ f ℓ / P = (∑ f ℓ) / P`. -/
lemma sum_div_pull (P : ℝ) (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ ℓ ∈ s, f ℓ / P) = (∑ ℓ ∈ s, f ℓ) / P := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/- Scaling a sum of squares by `1/P^2` inside the square root, for `P > 0`. -/
lemma sqrt_sum_sq_scale (P : ℝ) (hP : 0 < P) (s : Finset ℕ) (f : ℕ → ℝ) :
    Real.sqrt (∑ ℓ ∈ s, (f ℓ / P) ^ 2) = Real.sqrt (∑ ℓ ∈ s, f ℓ ^ 2) / P := by
  have hP2 : 0 < P ^ 2 := sq_pos_of_pos hP
  have hA : 0 ≤ ∑ ℓ ∈ s, f ℓ ^ 2 := Finset.sum_nonneg (fun ℓ _ => sq_nonneg (f ℓ))
  calc
    Real.sqrt (∑ ℓ ∈ s, (f ℓ / P) ^ 2)
        = Real.sqrt (∑ ℓ ∈ s, f ℓ ^ 2 / P ^ 2) := by
          simp only [div_pow]
        _ = Real.sqrt ((∑ ℓ ∈ s, f ℓ ^ 2) / P ^ 2) := by
          rw [sum_div_pull (P ^ 2) s (fun ℓ => f ℓ ^ 2)]
        _ = Real.sqrt (∑ ℓ ∈ s, f ℓ ^ 2) / Real.sqrt (P ^ 2) := by
          rw [Real.sqrt_div hA]
        _ = Real.sqrt (∑ ℓ ∈ s, f ℓ ^ 2) / P := by
          rw [Real.sqrt_sq (le_of_lt hP)]

theorem solution (p : Params) (P : ℝ) (hP : (0 : ℝ) < P) (j i : ℕ) :
  p.firstTerm P j i = p.F j i - p.E j i / P := by
  let S : Finset ℕ := Icc ((j - i * p.N) * p.q + 1) ((j - 1) * p.q + 1)
  unfold Params.firstTerm Params.F Params.E
  have hPne : P ≠ 0 := ne_of_gt hP
  have hμa : (∑ ℓ ∈ S, p.μa ℓ / P) = (∑ ℓ ∈ S, p.μa ℓ) / P :=
    sum_div_pull P S (p.μa)
  have hσa : Real.sqrt (∑ ℓ ∈ S, (p.σa ℓ / P) ^ 2) = Real.sqrt (∑ ℓ ∈ S, p.σa ℓ ^ 2) / P :=
    sqrt_sum_sq_scale P hP S (p.σa)
  rw [hμa, hσa]
  field_simp [hPne]
  ring
end P2MHole01_668ae211

/-- The closed form of the first constraint family: `firstTerm P j i = F^j_i - E^j_i / P` for
`P > 0` (the `μ^a/P` and `γ^a √(σ^a/P)` terms are exactly `-E^j_i / P`). -/
-- riskiest
lemma first_term_closed_form (p : Params) (P : ℝ) (hP : 0 < P) (j i : ℕ) :
    p.firstTerm P j i = p.F j i - p.E j i / P := by
  (first | exact P2MHole01_668ae211.solution p P hP j i | (apply P2MHole01_668ae211.solution <;> assumption))

/-- When `F^j_i ≤ α` and `E^j_i ≥ 0`, the first constraint for `j`, `i` holds unconditionally. -/
lemma first_le_alpha_of_hE (p : Params) (P : ℝ) (hP : 0 < P) (j i : ℕ)
    (hF : p.F j i ≤ p.α) (hE : 0 ≤ p.E j i) :
    p.firstTerm P j i ≤ p.α := by
  rw [first_term_closed_form p P hP j i, sub_le_iff_le_add]
  linarith [div_nonneg hE hP.le]

namespace P2MHole02_f7a71924
theorem solution (p : Params) (P : ℝ) (hP : (0 : ℝ) < P) (j i : ℕ) (hF : p.F j i > p.α) :
  p.firstTerm P j i ≤ p.α ↔ P ≤ p.E j i / (p.F j i - p.α) := by
  have hden : 0 < p.F j i - p.α := sub_pos.mpr hF
  have hPsq : Real.sqrt (P ^ 2) = P := by rw [Real.sqrt_sq (le_of_lt hP)]
  set I := Icc ((j - i * p.N) * p.q + 1) ((j - 1) * p.q + 1) with hI
  set sA := ∑ ℓ ∈ I, p.μa ℓ with hsA
  set rA := ∑ ℓ ∈ I, (p.σa ℓ) ^ 2 with hrA
  set sM := ∑ ℓ ∈ range (i + 1), ∑ r ∈ Icc ((j - ℓ * p.N - 1) * p.q + 1) ((j - ℓ * p.N) * p.q), p.μs r with hsM
  set rS := ∑ ℓ ∈ range (i + 1), ∑ r ∈ Icc ((j - ℓ * p.N - 1) * p.q + 1) ((j - ℓ * p.N) * p.q), (p.σs r) ^ 2 with hrS
  set sT := ∑ ℓ ∈ range (i + 1), p.β * Real.sqrt ((p.q : ℝ) + 1) / p.v (j - ℓ * p.N) with hsT
  set rAP := ∑ ℓ ∈ I, (p.σa ℓ / P) ^ 2 with hrAP
  have hEdef : p.E j i = sA - p.γa * Real.sqrt rA := by rfl
  have hFdef : p.F j i = sM + p.γs * Real.sqrt rS + sT := by rfl
  have hLdef : p.firstTerm P j i =
      -(∑ ℓ ∈ I, p.μa ℓ / P) + p.γa * Real.sqrt rAP + sM + p.γs * Real.sqrt rS + sT := by rfl
  have hsumdiv : ∑ ℓ ∈ I, p.μa ℓ / P = sA / P := by
    simp [div_eq_mul_inv, Finset.sum_mul, hsA]
  have hrAPeq : rAP = rA / P ^ 2 := by
    simp [hrAP, div_eq_mul_inv, Finset.sum_mul, hrA, mul_pow, inv_pow]
  have hrApos : 0 ≤ rA := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq : Real.sqrt (rA / P ^ 2) = Real.sqrt rA / P := by
    rw [Real.sqrt_div hrApos, hPsq]
  have hLT : p.firstTerm P j i = -(sA / P) + p.γa * Real.sqrt rA / P + p.F j i := by
    calc
      p.firstTerm P j i = -(∑ ℓ ∈ I, p.μa ℓ / P) + p.γa * Real.sqrt rAP + sM + p.γs * Real.sqrt rS + sT := hLdef
      _ = -(sA / P) + p.γa * Real.sqrt rAP + sM + p.γs * Real.sqrt rS + sT := by rw [hsumdiv]
      _ = -(sA / P) + p.γa * Real.sqrt (rA / P ^ 2) + sM + p.γs * Real.sqrt rS + sT := by rw [hrAPeq]
      _ = -(sA / P) + p.γa * (Real.sqrt rA / P) + sM + p.γs * Real.sqrt rS + sT := by rw [hsq]
      _ = -(sA / P) + p.γa * Real.sqrt rA / P + sM + p.γs * Real.sqrt rS + sT := by ring
      _ = -(sA / P) + p.γa * Real.sqrt rA / P + (sM + p.γs * Real.sqrt rS + sT) := by ring
      _ = -(sA / P) + p.γa * Real.sqrt rA / P + p.F j i := by rw [← hFdef]
  have hkey : (p.firstTerm P j i ≤ p.α) ↔ P * (p.F j i - p.α) ≤ p.E j i := by
    rw [hLT]
    have hl : (-(sA / P) + p.γa * Real.sqrt rA / P + p.F j i ≤ p.α) ↔
        P * (p.F j i - p.α) ≤ sA - p.γa * Real.sqrt rA := by
      constructor
      · intro h
        field_simp [ne_of_gt hP] at h ⊢
        linarith
      · intro h
        field_simp [ne_of_gt hP] at h ⊢
        linarith
    rw [hl, hEdef]
  have hdiv : (P ≤ p.E j i / (p.F j i - p.α)) ↔ P * (p.F j i - p.α) ≤ p.E j i := by
    field_simp [ne_of_gt hden]
  rw [hkey, hdiv]
end P2MHole02_f7a71924

/-- When `F^j_i > α` (that is, `i ∈ s^j_2`), the first constraint for `j`, `i` is equivalent to
`P ≤ E^j_i / (F^j_i - α)`. -/
lemma first_le_alpha_iff_gt (p : Params) (P : ℝ) (hP : 0 < P) (j i : ℕ)
    (hF : p.F j i > p.α) :
    p.firstTerm P j i ≤ p.α ↔ P ≤ p.E j i / (p.F j i - p.α) := by
  (first | exact P2MHole02_f7a71924.solution p P hP j i hF | (apply P2MHole02_f7a71924.solution <;> assumption))

namespace P2MHole03_c4036097
theorem solution (p : Params) (P : ℝ) (hP : (0 : ℝ) < P) :
  ↑P ≤ p.PBar ↔ ∀ j ∈ Icc (p.N + (1 : ℕ)) p.m, ∀ i ∈ p.s2 j, P ≤ p.E j i / (p.F j i - p.α) := by
  constructor
  · intro h
    have hrfl : p.PBar =
        (Icc (p.N + 1) p.m).inf (fun j' => (p.s2 j').inf (fun i' => ((p.E j' i' / (p.F j' i' - p.α) : ℝ) : WithTop ℝ))) := rfl
    rw [hrfl] at h
    intro j hj i hi
    have hF : (Icc (p.N + 1) p.m).inf (fun j' => (p.s2 j').inf (fun i' => ((p.E j' i' / (p.F j' i' - p.α) : ℝ) : WithTop ℝ))) ≤
        (p.s2 j).inf (fun i' => ((p.E j i' / (p.F j i' - p.α) : ℝ) : WithTop ℝ)) := by
      exact Finset.inf_le hj
    have hG : (p.s2 j).inf (fun i' => ((p.E j i' / (p.F j i' - p.α) : ℝ) : WithTop ℝ)) ≤
        ((p.E j i / (p.F j i - p.α) : ℝ) : WithTop ℝ) := by
      exact Finset.inf_le hi
    exact WithTop.coe_le_coe.mp (le_trans h (le_trans hF hG))
  · intro h
    have hrfl : p.PBar =
        (Icc (p.N + 1) p.m).inf (fun j' => (p.s2 j').inf (fun i' => ((p.E j' i' / (p.F j' i' - p.α) : ℝ) : WithTop ℝ))) := rfl
    rw [hrfl]
    apply Finset.le_inf
    intro j hj
    apply Finset.le_inf
    intro i hi
    exact WithTop.coe_le_coe.mpr (h j hj i hi)
end P2MHole03_c4036097

/-- For `P > 0` (so `(P : WithTop ℝ) ≠ ⊤`), `P ≤ P̄^N` is the same as
`P ≤ E^j_i / (F^j_i - α)` for every `j ∈ {N+1, …, m}` and every `i ∈ s^j_2`; an empty `s^j_2`
contributes `⊤`, so the case `m = N` (all `s^j_2` empty) is included. -/
lemma top_le_PBar_iff (p : Params) (P : ℝ) (hP : 0 < P) :
    (P : WithTop ℝ) ≤ p.PBar ↔
      ∀ j ∈ Icc (p.N + 1) p.m, ∀ i ∈ p.s2 j, P ≤ p.E j i / (p.F j i - p.α) := by
  (first | exact P2MHole03_c4036097.solution p P hP | (apply P2MHole03_c4036097.solution <;> assumption))

/- **The constraints for `j > N`**, proof of Proposition 1, p.40 (Fatehi–Wagner, Crowdsourcing
Last-Mile Deliveries, SSRN 3434625), corrected. For `P > 0`: under `E^j_i ≥ 0` for the `i` with
`F^j_i ≤ α`, the first constraint of Problem (14) for a set `j ∈ {N+1, …, m}` holds if and only if
`P ≤ E^j_i / (F^j_i - α)` for every `i ∈ s^j_2`; and if this hypothesis holds for every such `j`, the
whole first family holds if and only if `P ≤ P̄^N`. -/
theorem solution (p : Params) (P : ℝ) (hP : 0 < P) :
    (∀ j ∈ Icc (p.N + 1) p.m, p.HEAt j →
      ((∀ i ∈ Icc 1 (p.a j), p.firstTerm P j i ≤ p.α) ↔
        ∀ i ∈ p.s2 j, P ≤ p.E j i / (p.F j i - p.α))) ∧
    (p.HE → (p.FirstFamily P ↔ (P : WithTop ℝ) ≤ p.PBar)) := by
  constructor
  · intro j hj hjE
    constructor
    · intro hf; intro i hi
      exact (first_le_alpha_iff_gt p P hP j i (sub_lt_zero.mp (Finset.mem_filter.mp hi |>.2))).1
          (hf i (Finset.mem_filter.mp hi |>.1))
    · intro hs; intro i hi
      by_cases hm : i ∈ p.s2 j
      · exact (first_le_alpha_iff_gt p P hP j i (sub_lt_zero.mp (Finset.mem_filter.mp hm |>.2))).2 (hs i hm)
      · have hF : p.F j i ≤ p.α := by
          by_contra h
          push Not at h
          exact hm (Finset.mem_filter.mpr ⟨hi, sub_lt_zero.mpr h⟩)
        exact first_le_alpha_of_hE p P hP j i hF (hjE i hi hF)
  · intro hHE; constructor
    · intro hf
      refine (top_le_PBar_iff p P hP).2 fun j hj i hi => ?_
      exact (first_le_alpha_iff_gt p P hP j i (sub_lt_zero.mp (Finset.mem_filter.mp hi |>.2))).1
          (hf j hj i (Finset.mem_filter.mp hi |>.1))
    · intro ht
      intro j hj i hi
      by_cases hm : i ∈ p.s2 j
      · exact (first_le_alpha_iff_gt p P hP j i (sub_lt_zero.mp (Finset.mem_filter.mp hm |>.2))).2
          (((top_le_PBar_iff p P hP).1 ht) j hj i hm)
      · have hF : p.F j i ≤ p.α := by
          by_contra h
          push Not at h
          exact hm (Finset.mem_filter.mpr ⟨hi, sub_lt_zero.mpr h⟩)
        exact first_le_alpha_of_hE p P hP j i hF ((hHE j hj) i hi hF)
