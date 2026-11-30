-- Prove2me | solution 1 for GroundTheory.LocalField.ord_apply_of_vle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:23:37.481684+00:00
-- url     : https://prove2.me/submissions/ab0a31a8-1823-4684-9d08-302c3de9d698

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_03.hex_e2.Thm_GroundTheory_LocalField_unitsEquivIntProd_fst
import Theorems.hex_96.hex_5c.Thm_GroundTheory_LocalField_unitsEquivIntProd_symm_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  (e : K ≃+* K') (he : ∀ x y : K, e x ≤ᵥ e y ↔ x ≤ᵥ y)
include he
namespace GroundTheory.LocalField
theorem _root_.solution (x : Kˣ) : ord (e (x : K)) = ord (x : K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ' : Irreducible (integerEquivOfVle e he ϖ) :=
    (MulEquiv.irreducible_iff (f := (integerEquivOfVle e he).toMulEquiv) (x := ϖ)).2 hϖ
  set p := unitsEquivIntProd hϖ x
  have hx : (x : K) = (ϖ : K) ^ Multiplicative.toAdd p.1 * ((p.2 : 𝒪[K]) : K) := by
    rw [← coe_unitsOfIntProd hϖ, ← unitsEquivIntProd_symm_apply, MulEquiv.symm_apply_apply]
  set y : K'ˣ := unitsOfIntProd hϖ' (p.1, Units.map (integerEquivOfVle e he).toMonoidHom p.2)
  have hy : e (x : K) = (y : K') := by
    rw [coe_unitsOfIntProd, hx, map_mul, map_zpow₀]
    rfl
  have h2 : (unitsEquivIntProd hϖ' y).1 = p.1 := by
    change ((unitsEquivIntProd hϖ') ((unitsEquivIntProd hϖ').symm _)).1 = _
    rw [MulEquiv.apply_symm_apply]
  rw [unitsEquivIntProd_fst] at h2
  rw [hy]
  exact Multiplicative.ofAdd.injective (h2.trans (unitsEquivIntProd_fst hϖ x))
end GroundTheory.LocalField
