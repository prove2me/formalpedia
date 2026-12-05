-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:56:02.124721+00:00
-- url     : https://prove2.me/submissions/fadb0373-aa3f-4352-88f8-e81bb0f98cf0

import Mathlib
import Definitions.hex_43.hex_2e.Def_WeilConjectures_TraceFormula_FinitenessRadicialLcc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.isFiniteLocallyConstant_of_forall`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

/-- Local triviality criterion -/
theorem _root_.solution {X : Scheme.{u}} (G : SmallEtaleAbelianSheaf X)
    (H : ∀ x : X, ∃ (U : Scheme.{u}) (f : U ⟶ X) (_ : Etale f) (M : Ab.{u + 1})
      (_ : Finite (ToType M)), x ∈ Set.range f ∧
        Nonempty ((smallEtalePullback f).obj G ≅ constSh U M)) :
    IsFiniteLocallyConstant G := by
  choose U f hf M hM hx e using H
  let cover : Scheme.Cover.{u} (Scheme.precoverage @AlgebraicGeometry.Etale) X :=
    Scheme.Cover.mkOfCovers X.carrier U f (fun x ↦ by
      obtain ⟨y, hy⟩ := hx x
      exact ⟨x, y, hy⟩) hf
  let _ : X.Over X := ⟨𝟙 X⟩
  let ov : cover.Over X := by
    letI (j : cover.I₀) : (cover.X j).Over X := ⟨cover.f j⟩
    exact { isOver_map := fun _ => { comp_over := rfl } }
  exact ⟨{
    cover := cover
    «over» := ov
    etale := by
      let _ := ov
      exact fun j => cover.map_prop j
    coefficient := M
    coefficient_finite := hM
    pullbackIso := fun j ↦ (e j).some }⟩

section Descent

variable {V' V : Scheme.{u}} (h : V' ⟶ V) [IsIntegralHom h] [UniversallyInjective h]
  [Surjective h]

end Descent

end WeilConjectures.TraceFormula.Finiteness
end

end
