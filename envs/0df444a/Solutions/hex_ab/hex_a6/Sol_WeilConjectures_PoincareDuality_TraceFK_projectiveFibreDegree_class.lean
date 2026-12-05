-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.projectiveFibreDegree_class
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:18.156065+00:00
-- url     : https://prove2.me/submissions/8c158fd4-65ef-49f5-87bf-1e570c4959f0

import Mathlib
import Definitions.hex_62.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass
import Definitions.hex_43.hex_47.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineFibreClassTraceHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.projectiveFibreDegree_class`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
open WeilConjectures.ProjLine WeilConjectures.HigherDirectImage.Curve

namespace WeilConjectures.PoincareDuality.TraceFK

section

variable {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
  (ρ : A →+* Ω) (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m]
  {ζ : A} (hζ : ζ ^ m = 1)
  (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
  (hmΩ : (m : Ω) ≠ 0)

set_option backward.isDefEq.respectTransparency.types false in

/-- The degree of a fibre class is the Kummer degree -/
theorem _root_.solution (t : (constZN (P1 Ω) m).H 2) :
    projectiveLineFibreDegree ρ v m hζ hu hmΩ (projectiveFibreClass v m t) =
      H2muEquivZMod (P1.π Ω) m hmΩ
        (Sheaf.H.map (phi (P1.π Ω) m (isPrimitiveRoot_map m hζ hu ρ)) 2 t) := by
  let e := extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 Ω))).symm (Functor.obj (smallEtalePullback v) (constZN (P1 A) m)) 2
  let c := constIso v (ZN.{0} m)
  let f := phi (P1.π Ω) m (isPrimitiveRoot_map m hζ hu ρ)
  change H2muEquivZMod (P1.π Ω) m hmΩ
      (Sheaf.H.map (c.hom ≫ f) 2 (e (e.symm (Sheaf.H.map c.inv 2 t)))) =
    H2muEquivZMod (P1.π Ω) m hmΩ (Sheaf.H.map f 2 t)
  have hc : Sheaf.H.map c.hom 2 (Sheaf.H.map c.inv 2 t) = t := by
    rw [← Sheaf.H.map_comp_apply, c.inv_hom_id, Sheaf.H.map_id_apply]
  rw [AddEquiv.apply_symm_apply, Sheaf.H.map_comp_apply, hc]

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ (P1 Ω)) [IsFinite p] [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]

end

end WeilConjectures.PoincareDuality.TraceFK
end

end
