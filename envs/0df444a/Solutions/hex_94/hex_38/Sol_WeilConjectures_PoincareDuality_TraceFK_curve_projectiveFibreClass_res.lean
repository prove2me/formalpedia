-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.curve_projectiveFibreClass_res
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:47:11.81582+00:00
-- url     : https://prove2.me/submissions/067db114-4144-4c4f-aa40-66e33fa1d27a

import Mathlib
import Definitions.hex_62.hex_22.Def_WeilConjectures_PoincareDuality_TraceFKRelativeCurveTransferClass
import Theorems.hex_60.hex_45.Thm_WeilConjectures_PoincareDuality_TraceFK_res_freeTerminal_coefficient
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.curve_projectiveFibreClass_res`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.Etale.TraceFlat WeilConjectures.Etale.GabberAffine
open WeilConjectures.HigherDirectImage.Curve
namespace WeilConjectures.PoincareDuality.TraceFK

/-- Restriction to the projective fibre respects the normalization by the terminal free sheaf -/
theorem _root_.solution {A Ω : Type} [CommRing A] [Field Ω] [IsAlgClosed Ω]
    (v : P1 Ω ⟶ P1 A) (m : ℕ) [NeZero m] (t : (constZN (P1 A) m).H 2) :
    res v (constZN (P1 A) m) 2
      (extPrecompIso (freeSheafTerminalIso _ (termIsTerminal (P1 A)))
        (constZN (P1 A) m) 2 t) =
    projectiveFibreClass v m (pullbackCoeff v (betaConst v (ZN.{0} m)) 2 t) := by
  let c := constIso v (ZN.{0} m)
  let e := freeSheafTerminalIso (smallEtaleSiteTopology (P1 Ω)) (termIsTerminal (P1 Ω))
  let t' := pullbackCoeff v (betaConst v (ZN.{0} m)) 2 t
  have hr := res_freeTerminal_coefficient v (constZN (P1 A) m)
    (constZN (P1 Ω) m) c.hom 2 t
  have hh := congrArg (fun x => x.comp (Ext.mk₀ c.inv) (add_zero 2)) hr
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, c.hom_inv_id,
    Ext.comp_mk₀_id] at hh
  refine hh.trans ?_
  change ((Ext.mk₀ e.hom).comp t' (zero_add 2)).comp (Ext.mk₀ c.inv) (add_zero 2) =
    (Ext.mk₀ e.hom).comp (t'.comp (Ext.mk₀ c.inv) (add_zero 2)) (zero_add 2)
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

end WeilConjectures.PoincareDuality.TraceFK
end

end
