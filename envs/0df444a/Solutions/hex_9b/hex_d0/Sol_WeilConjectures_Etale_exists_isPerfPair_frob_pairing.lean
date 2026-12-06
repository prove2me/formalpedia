-- Prove2me | solution 1 for WeilConjectures.Etale.exists_isPerfPair_frob_pairing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T18:32:19.156334+00:00
-- url     : https://prove2.me/submissions/b2e75950-85a1-4316-a8a8-a4cb19bce672

import Mathlib
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_cd.hex_41.Def_WeilConjectures_Etale_WeilData
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Theorems.hex_f5.hex_88.Thm_WeilConjectures_Etale_exists_isPerfPair_hrat_of_perfect_finite_level_pairings
import Theorems.hex_61.hex_72.Thm_WeilConjectures_Etale_exists_perfect_finite_level_pairings_frobenius
import Theorems.hex_2b.hex_99.Thm_WeilConjectures_TraceFormula_Univ_perfectModelHyp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_isPerfPair_frob_pairing`

P. Deligne, Cohomologie étale (SGA 4½), « Rapport sur la formule des traces », 4.9-4.12; « Dualité », Théorème 1.3. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.TraceFormula

/-- Poincaré duality pairings on `ℓ`-adic cohomology, compatible with Frobenius. -/
theorem _root_.solution {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p) :
    ∃ pair : ∀ i, Hrat ℓ (geom f) i →ₗ[ℚ_[ℓ]] Hrat ℓ (geom f) (2 * n - i) →ₗ[ℚ_[ℓ]] ℚ_[ℓ],
      (∀ i ≤ 2 * n, (pair i).IsPerfPair) ∧
      ∀ i ≤ 2 * n, ∀ x y, pair i (Frob p f ℓ i x) (Frob p f ℓ (2 * n - i) y) =
        (Nat.card k : ℚ_[ℓ]) ^ n * pair i x y := by
  obtain ⟨M⟩ := Univ.perfectModelHyp p ℓ k n Y f inferInstance inferInstance hproj hℓ
  obtain ⟨pairQ, hperf, hlev, hfr⟩ := WeilConjectures.Etale.exists_perfect_finite_level_pairings_frobenius ℓ p f n hproj hℓ
  obtain ⟨pair, hp, hs⟩ :=
    WeilConjectures.Etale.exists_isPerfPair_hrat_of_perfect_finite_level_pairings ℓ (geomFrob p f) (2 * n) M (Nat.card k ^ n) pairQ hperf hlev hfr
  refine ⟨pair, hp, fun i hi x y ↦ ?_⟩
  have h := hs i hi x y
  push_cast at h
  exact h

end WeilConjectures.PoincareDuality
