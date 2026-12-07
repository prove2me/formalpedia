-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.projectiveLineKummer_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:43:06.231258+00:00
-- url     : https://prove2.me/submissions/fe14b2ae-1cce-4524-99ad-43a9fb3c410f

import Mathlib
import Definitions.hex_2e.hex_3f.Def_WeilConjectures_HigherDirectImage_CurveDivMVHeavy10
import Definitions.hex_57.hex_28.Def_WeilConjectures_HigherDirectImage_CurveH2GenHeavy
import Definitions.hex_46.hex_d8.Def_WeilConjectures_HigherDirectImage_CurveSecBCHeavy4
import Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
import Theorems.hex_25.hex_ef.Thm_WeilConjectures_HigherDirectImage_Curve_res_mvGmExt

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.projectiveLineKummer_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.line_unit_after_pullback from Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
open private WeilConjectures.PoincareDuality.TraceFK.opU_eq_secCompl from Definitions.hex_1e.hex_60.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibre

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GabberAffine
open WeilConjectures.ProjLine
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.TraceFormula.Finiteness (infι_π)

namespace WeilConjectures.PoincareDuality.TraceFK
open private line_unit_after_pullback from Definitions.hex_6a.hex_20.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibreHeavy
open private opU_eq_secCompl from Definitions.hex_1e.hex_60.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerFibre

variable {A : Type} [CommRing A] {L : Type} [Field L] [IsAlgClosed L]

set_option backward.isDefEq.respectTransparency.types false in

/-- The Kummer class has degree one on fibres -/
theorem _root_.solution {ρ : A →+* L} {g : P1 L ⟶ P1 A}
    (hP : IsPullback g (P1.π L) (P1.π A) (Spec.map (CommRingCat.ofHom ρ)))
    (m : ℕ) [NeZero m] {ζ : A} (hζ : ζ ^ m = 1)
    (hu : ∀ k : ℕ, 0 < k → k < m → IsUnit (ζ ^ k - 1))
    (hm : IsUnit (m : Γ(P1 A, ⊤))) (hn : (m : L) ≠ 0) :
    let hζ' := isPrimitiveRoot_map m hζ hu ρ
    H2muEquivZMod (P1.π L) m hn
      ((Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal (P1 L))).inv).comp
        ((res g _ 2 (projectiveLineKummerClass A m hζ hu hm)).comp
          (Ext.mk₀ ((constIso g (ZN.{0} m)).hom ≫ phi (P1.π L) m hζ')) (add_zero 2))
        (zero_add 2)) = -1 := by
  let U := opU A
  let V := opV A
  let t := (V.topIso.inv (ψV A Polynomial.X))
  let U' := g ⁻¹ᵁ U
  let V' := g ⁻¹ᵁ V
  let t' := (g ∣_ V).appTop t
  have hgeom : ∃ (x : P1 L) (hx : x ∈ V'), (∀ y : P1 L, y ∉ U' ↔ y = x) ∧
      Ideal.span {germAt V' t' x hx} = IsLocalRing.maximalIdeal ((P1 L).presheaf.stalk x) ∧
      IsUnit ((mvInterToV U' V').appTop t') := by
    change ∃ (x : P1 L) (hx : x ∈ g ⁻¹ᵁ opV A),
      (∀ y : P1 L, y ∉ g ⁻¹ᵁ opU A ↔ y = x) ∧ _ ∧
      IsUnit ((mvInterToV (g ⁻¹ᵁ opU A) (g ⁻¹ᵁ opV A)).appTop t')
    rw [opU_eq_secCompl]
    exact (secBC_interface (infι_π A) hP (isClosed_range_sec (infι_π A))
      (isAffineOpen_opV A) (infinity_in_opV A) (ker_lineCoordinate A)).2.2.2
  obtain ⟨x, hx, hU', hord, hunit⟩ := hgeom
  let hcover := preimage_sup_eq_top g (opU_sup_opV A)
  have hgen := H2muEquivZMod_bdry_mvGmClass (P1.π L) U' V' hcover t' hunit
    hx hU' hord m hn
  have hres := res_zClass (P1.π A) m hζ hu hm g (P1.π L) ρ hP.w
    (isPrimitiveRoot_map m hζ hu ρ) (isUnit_natCast (P1.π L) m hn) (projectiveLinePicClass A)
  have hmv := res_mvGmExt g U V (opU_sup_opV A) (lineTransitionUnit A)
  rw [line_unit_after_pullback g hunit] at hmv
  dsimp only
  rw [projectiveLineKummerClass, hres]
  change H2muEquivZMod (P1.π L) m hn
    ((Ext.mk₀ (freeSheafTerminalIso _ (termIsTerminal (P1 L))).inv).comp
      (((res g (Gm (P1 A)) 1 (mvGmExt U V (opU_sup_opV A) (lineTransitionUnit A))).comp
        (Ext.mk₀ (flat g (betaGm g))) (add_zero 1)).comp
        (Kummer.shortExact m (isUnit_natCast (P1.π L) m hn)).extClass rfl) (zero_add 2)) = -1
  rw [hmv, ← Ext.comp_assoc] <;> try rfl
  exact hgen

end WeilConjectures.PoincareDuality.TraceFK
end

end
