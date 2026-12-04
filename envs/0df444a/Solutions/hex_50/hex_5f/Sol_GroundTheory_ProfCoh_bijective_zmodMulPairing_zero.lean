-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_zmodMulPairing_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:37.518751+00:00
-- url     : https://prove2.me/submissions/8c656854-a8c0-478d-8fbc-c0d24bcf7d15

import Mathlib
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Theorems.hex_39.hex_fa.Thm_GroundTheory_ProfCoh_zmodH0Class_surjective
import Theorems.hex_34.hex_5a.Thm_GroundTheory_ProfCoh_cupPairing_zmodH0Class

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ}
variable [NeZero n] (D' : Rep.{u} (ULift.{u} ℤ) H) [IsDiscreteRep D'] (hD : ∀ d : D', n • d = 0)
namespace GroundTheory.ProfCoh
theorem _root_.solution (T : cohomology D' 2 →+ ZMod n)
    (hT : Function.Bijective T) (h : 0 + 2 = 2) :
    Function.Bijective (fun x : cohomology (zmodRep.{u} H n) 0 =>
      T.comp (bilinAddHom (cupPairing (zmodMulPairing n D' hD) h) x)) := by
  obtain ⟨y₀, hy₀⟩ := hT.2 1
  have hF : ∀ (a : ZMod n) (y : cohomology D' 2),
      T.comp (bilinAddHom (cupPairing (zmodMulPairing n D' hD) h) (zmodH0Class a)) y =
        a.val • T y := by
    intro a y
    rw [AddMonoidHom.comp_apply, bilinAddHom_apply, cupPairing_zmodH0Class, map_nsmul]
  constructor
  · intro x x' hxx'
    obtain ⟨a, rfl⟩ := zmodH0Class_surjective x
    obtain ⟨a', rfl⟩ := zmodH0Class_surjective x'
    have key := DFunLike.congr_fun hxx' y₀
    beta_reduce at key
    rw [hF, hF, hy₀, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val] at key
    rw [key]
  · intro χ
    refine ⟨zmodH0Class (χ y₀), AddMonoidHom.ext fun y => ?_⟩
    beta_reduce
    rw [hF]
    have hy : y = (T y).val • y₀ :=
      hT.1 (by rw [map_nsmul, hy₀, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val])
    conv_rhs => rw [hy]
    rw [map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      mul_comm]
end GroundTheory.ProfCoh
