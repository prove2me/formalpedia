-- Prove2me | solution 1 for GlobalTheory.ZH.RatModel.IsHom.div_of_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:51:36.826296+00:00
-- url     : https://prove2.me/submissions/e3cc29be-9ed6-4d51-b590-aa183cf0d537

import Mathlib
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_bf.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomRangeSubset
import Theorems.hex_8b.hex_30.Thm_GlobalTheory_ZH_RatModel_IsHom_inv_mem_O
import Theorems.hex_1b.hex_c1.Thm_GlobalTheory_ZH_RatModel_Div_div_iff_isUnit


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
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
  {Ω' : Type} [Field Ω'] [Algebra o Ω'] {M' : RatModel o Ω'} {φ : Ω →ₐ[o] Ω'}
namespace GlobalTheory.ZH.RatModel
namespace IsHom
theorem _root_.solution {f : M'.Z ⟶ M.Z} (hf : M.IsHom M' φ f) {J : Type} {t : J → Ω} {i k : J} {z : M'.Z}
    (hk : M.Div t k (f z)) (h : M'.Div (fun j => φ (t j)) i z) : M.Div t i (f z) := by
  have h0 : t i / t k ≠ 0 := div_ne_zero ((map_ne_zero φ).1 h.1) hk.1
  exact (hk.div_iff_isUnit i).2 ((isUnit_O_iff _).2 ⟨h0, hf.inv_mem_O (hk.2 i) h0 (by simpa using h.2 k)⟩)
end IsHom
end GlobalTheory.ZH.RatModel
