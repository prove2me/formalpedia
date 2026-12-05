-- Prove2me | solution 1 for WeilConjectures.Etale.RSts.res_fibre_changed_coeff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T22:46:40.295089+00:00
-- url     : https://prove2.me/submissions/cbbbe4c7-de20-4c5e-803f-052837cf27f2

import Mathlib
import Definitions.hex_34.hex_b7.Def_WeilConjectures_P1Proper_ElemFibTorsion
import Definitions.hex_29.hex_9d.Def_WeilConjectures_Etale_PullbackCoeffComplement
import Theorems.hex_60.hex_45.Thm_WeilConjectures_PoincareDuality_TraceFK_res_freeTerminal_coefficient
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSts.res_fibre_changed_coeff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale.RSts

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false in

/-- Restriction to a fibre of a global class with changed coefficients -/
theorem _root_.solution {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) {F G' : SmallEtaleAbelianSheaf Y}
    {H₁ H₂ : SmallEtaleAbelianSheaf Y'} (κ : F ⟶ G') (C : (smallEtalePullback g).obj G' ⟶ H₁) (T : H₁ ⟶ H₂)
    (q : ℕ) (ξ : Abelian.Ext (freeSheaf (smallEtaleSiteTopology Y) (topEtale Y)) F q) :
    Sheaf.H.map T q (Sheaf.H.map C q (pullbackCoeff g ((smallEtalePullbackPushforwardAdjunction g).unit.app G') q
      (WeilConjectures.P1Proper.ElemFib.extTopEquiv G' q (ξ.comp (Abelian.Ext.mk₀ κ) (add_zero q))))) =
    WeilConjectures.P1Proper.ElemFib.extTopEquiv H₂ q
      ((GabberAffine.res g F q ξ).comp (Abelian.Ext.mk₀ ((smallEtalePullback g).map κ ≫ C ≫ T)) (add_zero q)) := by
  have h := res_freeTerminal_coefficient g F H₂ ((smallEtalePullback g).map κ ≫ C ≫ T) q
    (WeilConjectures.P1Proper.ElemFib.extTopEquiv F q ξ)
  have he : extPrecompIso (freeSheafTerminalIso (smallEtaleSiteTopology Y) (termIsTerminal Y)) F q
      (WeilConjectures.P1Proper.ElemFib.extTopEquiv F q ξ) = ξ :=
    (WeilConjectures.P1Proper.ElemFib.extTopEquiv F q).symm_apply_apply ξ
  rw [he] at h
  rw [h]
  refine Eq.trans ?_ ((WeilConjectures.P1Proper.ElemFib.extTopEquiv H₂ q).apply_symm_apply _).symm
  have hκ : WeilConjectures.P1Proper.ElemFib.extTopEquiv G' q (ξ.comp (Abelian.Ext.mk₀ κ) (add_zero q)) =
      Sheaf.H.map κ q (WeilConjectures.P1Proper.ElemFib.extTopEquiv F q ξ) := by
    show (Abelian.Ext.mk₀ _).comp (ξ.comp (Abelian.Ext.mk₀ κ) (add_zero q)) (zero_add q) =
      ((Abelian.Ext.mk₀ _).comp ξ (zero_add q)).comp (Abelian.Ext.mk₀ κ) (add_zero q)
    exact (Abelian.Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm
  have hL := pullbackCoeff_naturality g κ ((smallEtalePullback g).map κ)
    ((smallEtalePullbackPushforwardAdjunction g).unit.app F)
    ((smallEtalePullbackPushforwardAdjunction g).unit.app G')
    ((smallEtalePullbackPushforwardAdjunction g).unit_naturality κ).symm q
    (WeilConjectures.P1Proper.ElemFib.extTopEquiv F q ξ)
  have hR := pullbackCoeff_naturality g (𝟙 F) ((smallEtalePullback g).map κ ≫ C ≫ T)
    ((smallEtalePullbackPushforwardAdjunction g).unit.app F)
    (((smallEtalePullbackPushforwardAdjunction g).homEquiv F H₂) ((smallEtalePullback g).map κ ≫ C ≫ T))
    (by rw [Category.id_comp, Adjunction.homEquiv_unit]) q
    (WeilConjectures.P1Proper.ElemFib.extTopEquiv F q ξ)
  rw [Sheaf.H.map_id_apply] at hR
  rw [hκ, hL, hR, ← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]

end WeilConjectures.Etale.RSts
end

end
