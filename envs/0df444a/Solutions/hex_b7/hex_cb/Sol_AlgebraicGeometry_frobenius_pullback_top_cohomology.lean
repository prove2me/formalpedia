-- Prove2me | solution 1 for AlgebraicGeometry.frobenius_pullback_top_cohomology
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T13:07:25.325107+00:00
-- url     : https://prove2.me/submissions/67f4bf61-7852-47f9-a4fc-152538e75cf9

import Mathlib
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_b2.hex_49.Def_WeilConjectures_ProjectiveProper
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Theorems.hex_6e.hex_4b.Thm_AlgebraicGeometry_topTrace_pullback_finiteFlat
import Theorems.hex_88.hex_a7.Thm_WeilConjectures_PoincareDuality_locallyProjective_geomToSpec
import Theorems.hex_88.hex_58.Thm_WeilConjectures_Etale_Frobenius_geomFrob_finite_flat_rank

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.frobenius_pullback_top_cohomology`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

/-- SGA 4 XVIII 2.9 (Var 2) and XVIII 1.1.1; Deligne, SGA 4½ (Arcata) VI 3.1: for `f` smooth of dimension `n`,
geometrically irreducible and projective, and `ℓ ≠ p`, the geometric Frobenius acts by `qⁿ` on `H^{2n}(X_k̄, Q)`. -/
theorem solution (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p)
    (z : SmallEtaleCohomology (geom f) (qSh ℓ (geom f)) (2 * n)) :
    pullbackH (geomFrob p f) (qAb ℓ) (2 * n) z = (Nat.card k ^ n) • z := by
  haveI : IsProper f := WeilConjectures.isProper_of_isProjectiveOver f hproj
  haveI : IsProper (geomToSpec f) := MorphismProperty.pullback_snd f (toBase k) inferInstance
  haveI : SmoothOfRelativeDimension n (geomToSpec f) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange n).of_isPullback
      (IsPullback.of_hasPullback f (toBase k)) inferInstance
  haveI : IrreducibleSpace (geom f) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (geomToSpec f)
  have hℓ' : (ℓ : AlgebraicClosure k) ≠ 0 := WeilConjectures.Etale.natCast_ne_zero_algebraicClosure p hℓ
  obtain ⟨Tr, hTr⟩ := AlgebraicGeometry.topTrace_pullback_finiteFlat ℓ (geomToSpec f) n hℓ'
    (WeilConjectures.PoincareDuality.locallyProjective_geomToSpec f hproj)
  obtain ⟨hfin, hflat, hrank⟩ := WeilConjectures.Etale.Frobenius.geomFrob_finite_flat_rank p f n
  apply Tr.injective
  rw [map_nsmul]
  exact hTr (geomFrob p f) (geomFrobPow_toSpec p f 1) (Nat.card k ^ n) hfin hflat hrank z

end
