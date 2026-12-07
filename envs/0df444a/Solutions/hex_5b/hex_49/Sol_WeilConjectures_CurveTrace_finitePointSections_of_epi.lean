-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finitePointSections_of_epi
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:59:41.237137+00:00
-- url     : https://prove2.me/submissions/8e8dbe27-6bc1-422e-ab34-25dedcbd1c41

import Mathlib
import Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.finitePointSections_of_epi`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}}

variable {k : Type} [Field k] [IsAlgClosed k] [IsIntegral X]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]

include c in

/-- Finite sections at closed points pass to quotients on a curve -/
theorem _root_.solution {F G : SmallEtaleAbelianSheaf X}
    (φ : F ⟶ G) [Epi φ] (hF : FinitePointSections F) : FinitePointSections G := by
  intro x hx
  have : IsSepClosed (X.residueField x) := isSepClosed_residueField c x hx
  let ψ := (smallEtalePullback (X.fromSpecResidueField x)).map φ
  have hs : Function.Surjective (Sheaf.H.map ψ 0) := by
    intro y
    let hT := termIsTerminal (Spec (X.residueField x))
    obtain ⟨a, ha⟩ := surjective_app_of_epi (K := X.residueField x)
      ψ (termObj _) (Sheaf.H.equiv₀ _ hT y)
    refine ⟨(Sheaf.H.equiv₀ _ hT).symm a, ?_⟩
    apply (Sheaf.H.equiv₀ _ hT).injective
    rw [← Sheaf.H.equiv₀_naturality, AddEquiv.apply_symm_apply]
    exact ha
  have := hF x hx
  exact Finite.of_surjective _ hs

variable {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace
end

end
