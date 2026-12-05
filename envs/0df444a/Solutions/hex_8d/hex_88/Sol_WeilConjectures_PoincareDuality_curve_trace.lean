-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.curve_trace
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:38:36.726694+00:00
-- url     : https://prove2.me/submissions/07fe138a-9319-4bd2-a3df-94c6184ac72d

import Mathlib
import Definitions.hex_40.hex_2f.Def_WeilConjectures_CurveTrace_HcBasicHeavy3
import Definitions.hex_89.hex_10.Def_WeilConjectures_PoincareDuality_CurveTraceAuxHeavy3
import Theorems.hex_0d.hex_91.Thm_WeilConjectures_Etale_exists_compatible_roots
import Theorems.hex_1f.hex_99.Thm_WeilConjectures_PoincareDuality_CurveTr_subsingleton_H_qSh

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.curve_trace`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
  {Cb : Scheme.{0}} [IsIntegral Cb] (c : Cb ⟶ Spec (.of K)) [IsProper c]
  [SmoothOfRelativeDimension 1 c] {D : Scheme.{0}} (i : D ⟶ Cb) [IsClosedImmersion i]
  [IsFinite (i ≫ c)]

include c in

/-- The trace for curves -/
theorem _root_.solution (hℓ : (ℓ : K) ≠ 0) :
    Nonempty (SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) 2
      ≃+ QlZl ℓ) ∧
    ∀ r, 2 < r →
      Subsingleton (SmallEtaleCohomology Cb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme))
        r) := by

  obtain ⟨ζ, hζ, hζℓ⟩ := exists_compatible_roots K hℓ

  let eU : (shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme) ≅
      (shriek (jCompl i)).obj ((restr (jCompl i)).obj (qSh ℓ Cb)) :=
    (shriek (jCompl i)).mapIso
      (((restrIsoPullback (jCompl i)).app _) ≪≫ constIso (jCompl i) (qAb ℓ)).symm

  refine ⟨⟨(hIso eU 2).trans ((CurveTrace.HcEquivOfTwoLe i c (qSh ℓ Cb) 0).trans
    (CurveTr.H2qShEquiv c hℓ hζ hζℓ))⟩, fun r hr ↦ ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 3 := ⟨r - 3, by omega⟩
  have h3 : Subsingleton ((qSh ℓ Cb).H (q + 1 + 2)) := CurveTr.subsingleton_H_qSh c hℓ hζ q
  exact ((hIso eU (q + 1 + 2)).trans
    (CurveTrace.HcEquivOfTwoLe i c (qSh ℓ Cb) (q + 1))).toEquiv.subsingleton

end WeilConjectures.PoincareDuality
end

end
