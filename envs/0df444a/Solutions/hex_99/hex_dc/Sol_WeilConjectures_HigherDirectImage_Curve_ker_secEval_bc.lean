-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Curve.ker_secEval_bc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:31:52.921358+00:00
-- url     : https://prove2.me/submissions/34bc0f1e-718d-4404-83c5-ffcdca72de3e

import Mathlib
import Definitions.hex_0f.hex_da.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Curve.ker_secEval_bc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing TensorProduct

namespace WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

section BC

variable {R : Type} [CommRing R] {X : Scheme.{0}} {c : X ⟶ Spec (.of R)} {σ : Spec (.of R) ⟶ X}
  {L : Type} [Field L] {ρ : Spec (.of L) ⟶ Spec (.of R)} {Y : Scheme.{0}} {g : Y ⟶ X}
  {cY : Y ⟶ Spec (.of L)}

variable (hσ : σ ≫ c = 𝟙 _) (hP : IsPullback g cY c ρ)

/-- The local equation after base change to a field -/
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) (hσV : ⊤ ≤ σ ⁻¹ᵁ V) {t : Γ(X, V)}
    (ht : RingHom.ker (secEval σ V hσV) = Ideal.span {t}) :
    RingHom.ker (secEval (secBC hσ hP) (g ⁻¹ᵁ V) (top_le_secBC hσ hP hσV)) =
      Ideal.span {g.app V t} := by
  have ht0 : secEval σ V hσV t = 0 := by
    rw [← RingHom.mem_ker, ht]
    exact Ideal.mem_span_singleton_self t
  have ht'0 : secEval (secBC hσ hP) (g ⁻¹ᵁ V) (top_le_secBC hσ hP hσV) (g.app V t) = 0 := by
    rw [Scheme.Hom.app_eq_appLE, secEval_bc hσ hP hσV, ht0, map_zero]
  ext s
  constructor
  · intro hs
    obtain ⟨l, m, rfl⟩ := exists_decomp_bc hσ hP hV hσV ht (g ⁻¹ᵁ V) (by simp) le_rfl s
    rw [RingHom.mem_ker, map_add, map_mul, secEval_secPull (secBC_cY hσ hP),
      ← Scheme.Hom.app_eq_appLE, ht'0, zero_mul, add_zero] at hs
    rw [hs, map_zero, zero_add, ← Scheme.Hom.app_eq_appLE]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro hs
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [RingHom.mem_ker, map_mul, ht'0, mul_zero]

end BC

end WeilConjectures.HigherDirectImage.Curve
end

end
