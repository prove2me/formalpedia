-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Fr.mem_of_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:25.487581+00:00
-- url     : https://prove2.me/submissions/49166f04-7037-41e7-8b4b-3d23e54d4760

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_a6.hex_ad.Thm_GlobalTheory_ZH_RatModel_O_le_of_specializes
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
open GlobalTheory.FlagBundle.Fr
variable {M : RatModel F Ω} {k : ι → ℕ}
variable (S : Fr M m k)
variable {S} {z : M.Z} {A A' : Mat m Ω}
namespace GlobalTheory.FlagBundle.Fr
theorem _root_.solution (h : A ∈ S.S z) {ξ : M.Z} (hξ : ξ ⤳ z) : A ∈ S.S ξ := by
  obtain ⟨U, B, hz, hB, hU⟩ := S.loc z
  exact (hU ξ (hξ.mem_open U.isOpen hz) A).2
    (((hU z hz A).1 h).mono le_rfl fun _ hx => RatModel.O_le_of_specializes hξ hx)
end GlobalTheory.FlagBundle.Fr
