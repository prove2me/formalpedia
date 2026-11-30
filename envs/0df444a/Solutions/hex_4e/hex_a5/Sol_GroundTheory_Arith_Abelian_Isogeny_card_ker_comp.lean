-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.card_ker_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:43:28.045473+00:00
-- url     : https://prove2.me/submissions/64580678-ca9e-469d-8391-08282b2f4b01

import Mathlib
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Definitions.hex_82.hex_0b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogenyExists
import Definitions.hex_e5.hex_c1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilPairing
import Definitions.hex_af.hex_aa.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyRamification
import Theorems.hex_eb.hex_3d.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_comp
import Theorems.hex_98.hex_b6.Thm_GroundTheory_Arith_Abelian_Isogeny_pointMap_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' E'' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic] [E''.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (ψ : Isogeny E' E'') (φ : Isogeny E E') :
    Nat.card (ψ.comp φ).pointHom.ker = Nat.card ψ.pointHom.ker * Nat.card φ.pointHom.ker := by
  set K := (ψ.comp φ).pointHom.ker
  have hK : ∀ T, T ∈ K ↔ φ.pointMap T ∈ ψ.pointHom.ker := fun T => by
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, pointHom_apply, pointHom_apply, pointMap_comp]
  let h : K →+ ψ.pointHom.ker :=
    { toFun := fun T => ⟨φ.pointMap T, (hK T).mp T.2⟩
      map_zero' := Subtype.ext (φ.pointHom.map_zero)
      map_add' := fun S T => Subtype.ext (φ.pointMap_add S T) }
  have hsurj : Function.Surjective h := by
    rintro ⟨S, hS⟩
    obtain ⟨T, rfl⟩ := φ.pointMap_surjective S
    exact ⟨⟨T, (hK T).mpr hS⟩, rfl⟩
  have e1 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup h.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective h hsurj).toEquiv] at e1
  rw [e1]
  congr 1
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, by
        have := x.2
        rw [AddMonoidHom.mem_ker] at this ⊢
        exact congrArg Subtype.val this⟩
      invFun := fun T => ⟨⟨T.1, (hK T.1).mpr (by
        rw [AddMonoidHom.mem_ker] at ⊢
        have := T.2
        rw [AddMonoidHom.mem_ker, pointHom_apply] at this
        rw [pointHom_apply, this]; exact ψ.pointHom.map_zero)⟩, by
        rw [AddMonoidHom.mem_ker]
        exact Subtype.ext (by have := T.2; rwa [AddMonoidHom.mem_ker] at this)⟩
      left_inv := fun x => rfl
      right_inv := fun T => rfl }
end GroundTheory.Arith.Abelian.Isogeny
