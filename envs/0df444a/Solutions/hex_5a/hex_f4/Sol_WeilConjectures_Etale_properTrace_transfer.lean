-- Prove2me | solution 1 for WeilConjectures.Etale.properTrace_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T08:30:05.82289+00:00
-- url     : https://prove2.me/submissions/c45f0ada-0c79-42ef-acbe-b3beb52ca05d

import Mathlib
import Theorems.hex_87.hex_da.Thm_WeilConjectures_PoincareDuality_TraceFK_properTopLevels_readback
import Theorems.hex_71.hex_4e.Thm_WeilConjectures_Etale_generatorTraces_chart
import Theorems.hex_1d.hex_ea.Thm_WeilConjectures_Etale_generatorTraces_transfer_of_charts

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.properTrace_transfer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

/-- Condition (Var 3) for the constructed trace family -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [IsProper g]
    (hproj : LocallyProjective K g) (f : X ⟶ X)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] (hf : f ≫ g = g)
    (d : ℕ) [SmoothOfRelativeDimension d g]
    (ν : ℕ) (z : SmallEtaleCohomology X (const X (Lam.{0} ℓ ν)) (2 * d)) :
    (properTopLevels ℓ hℓ g hproj d).1.app ν z =
      (properTopLevels ℓ hℓ g hproj d).1.app ν
        (transferH f (finiteFlatTrace f) (Lam.{0} ℓ ν) (2 * d) z) := by
  haveI : SmoothOfRelativeDimension d (𝟙 X ≫ g) := by simpa only [Category.id_comp]
    using (inferInstance : SmoothOfRelativeDimension d g)
  rw [WeilConjectures.PoincareDuality.TraceFK.properTopLevels_readback ℓ hℓ g hproj d ν]
  exact generatorTraces_transfer_of_charts ℓ hℓ g hproj d (generatorTraces ℓ hℓ (𝟙 X) g hproj d)
    (fun _ ι _ D ν' ↦ generatorTraces_chart ℓ hℓ (𝟙 X) g hproj d ι D ν') f hf ν z

end WeilConjectures.Etale
end

end
