-- Prove2me | solution 1 for GlobalTheory.ZH.TestBasis.perp_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:55:41.794937+00:00
-- url     : https://prove2.me/submissions/6844da0c-0d85-4d7c-82a5-2b6609b08efc

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Theorems.hex_88.hex_42.Thm_GlobalTheory_ZH_TestBasis_exists_eStd_eq_linear
import Theorems.hex_01.hex_fd.Thm_GlobalTheory_ZH_Weights_eStd_swap
import Theorems.hex_d1.hex_8d.Thm_GlobalTheory_ZModPerp_exists_dual_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TestBasis
open FreeNear
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.TestBasis
theorem _root_.solution (H : AddSubgroup S.Gam) : S.perp (S.perp H) = H := by
  refine le_antisymm (fun x hx => ?_) fun x hx y hy => ?_
  · by_contra hxH
    let H' : Submodule (ZMod (S.r * S.N)) S.Gam := AddSubgroup.toZModSubmodule _ H
    obtain ⟨f, hf⟩ := ZModPerp.exists_dual_ne_zero (n := S.r * S.N) (q := H'.mkQ x)
      (fun h0 => hxH ((Submodule.Quotient.mk_eq_zero H').mp h0))
    obtain ⟨b, hb⟩ := exists_eStd_eq_linear _ _ (f ∘ₗ H'.mkQ)
    have hb' : b ∈ S.perp H := fun y hy => by
      rw [hb, LinearMap.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero H').mpr hy, map_zero]
    have h1 : eStd S.g _ x b = 0 := hx b hb'
    rw [Weights.eStd_swap, neg_eq_zero, hb] at h1
    exact hf h1
  · rw [Weights.eStd_swap, hy x hx, neg_zero]
end GlobalTheory.ZH.TestBasis
