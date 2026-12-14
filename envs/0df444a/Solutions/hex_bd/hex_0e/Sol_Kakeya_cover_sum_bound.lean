-- Prove2me | solution 1 for Kakeya.cover_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:12:08.185388+00:00
-- url     : https://prove2.me/submissions/29fcbe2f-534f-4ed5-a3c2-44e9672ed891

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs
import Theorems.hex_b3.hex_9b.Thm_Kakeya_cover_sum_bound_core
import Theorems.hex_0e.hex_20.Thm_Kakeya_exists_threshold_weights

open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



theorem solution {E : Set (Fin 2 → ℝ)}
    (hE : ∀ θ : ℝ, ∃ a : Fin 2 → ℝ, seg θ a ⊆ E) (d : ℝ) (hd0 : 0 < d) (hd2 : d < 2) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ t : ℕ → Set (Fin 2 → ℝ),
      (∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal (1 / 16)) → E ⊆ ⋃ n, t n →
      c ≤ ∑' n, (Metric.ediam (t n)) ^ d := by
  obtain ⟨δ, ρ, cw, hδpos, hρpos, hρlt, hcwdef, hcwsum, hcwkey⟩ :=
    exists_threshold_weights d hd2
  refine ⟨ENNReal.ofReal (δ ^ 2 * (2:ℝ) ^ (-d) / 130000), ?_, ?_⟩
  · rw [ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (by positivity)
  · intro t hEd hcov
    exact cover_sum_bound_core d hd0 hd2 δ hδpos cw
      (fun k hk => by
        rw [hcwdef k]
        exact mul_pos (mul_pos hδpos (pow_pos hρpos k))
          (by exact_mod_cast (by omega : 0 < k)))
      (fun k hk => hcwkey k hk) hcwsum t hE hEd hcov
