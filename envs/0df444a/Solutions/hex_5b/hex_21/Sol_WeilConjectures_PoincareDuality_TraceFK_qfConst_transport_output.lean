-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.qfConst_transport_output
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:20.129751+00:00
-- url     : https://prove2.me/submissions/9b22a471-2e07-45e9-8b1f-a24b3edf8b3a

import Mathlib
import Definitions.hex_4f.hex_cd.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceFiniteModelApp
import Definitions.hex_83.hex_32.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.qfConst_transport_output`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback

set_option backward.isDefEq.respectTransparency.types false in

theorem qfConst_trace_naturality {U P Y Y' : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y')
    [IsOpenImmersion j] [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : Y' ⟶ Y) (A : Ab.{1}) :
    let τ := qfTrace (openFiniteModel j p)
    let b := (constIso v A).hom
    τ.app ((PB v).obj (const Y A)) ≫ b =
      (higherDirectImage p 0).map ((shriek j).map ((PB (j ≫ p)).map b)) ≫ τ.app (const Y' A) := by
  intro τ b
  exact (τ.naturality b).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The output coefficient isomorphism commutes with the trace of a finite model -/
theorem _root_.solution {U P Y Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y') [IsOpenImmersion j] [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
    (v : Y' ⟶ Y) (A : Ab.{1}) {X : SmallEtaleAbelianSheaf Y'}
    (l : X ⟶ (higherDirectImage p 0).obj
      ((shriek j).obj ((smallEtalePullback (j ≫ p)).obj ((smallEtalePullback v).obj (const Y A))))) :
    (l ≫ (qfTrace (openFiniteModel j p)).app ((smallEtalePullback v).obj (const Y A))) ≫
      (constIso v A).hom =
    l ≫ (higherDirectImage p 0).map
      ((shriek j).map ((smallEtalePullback (j ≫ p)).map (constIso v A).hom)) ≫
      (qfTrace (openFiniteModel j p)).app (const Y' A) := by
  rw [Category.assoc]
  exact congrArg (l ≫ ·) (qfConst_trace_naturality j p v A)

end WeilConjectures.PoincareDuality.TraceFK
end

end
