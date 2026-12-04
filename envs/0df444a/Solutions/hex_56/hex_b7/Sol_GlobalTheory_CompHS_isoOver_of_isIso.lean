-- Prove2me | solution 1 for GlobalTheory.CompHS.isoOver_of_isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:06:14.783487+00:00
-- url     : https://prove2.me/submissions/cce1f0d0-491c-476f-a6e2-8e12c334f4c2

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_db.hex_85.Thm_GlobalTheory_CompHS_isoOver_of_isOpenImmersion
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {P B N : LB Y} {O O' : Y.Opens}
namespace GlobalTheory.CompHS
theorem _root_.solution (r : T ⟶ Y) [IsIso (r ∣_ O)] : IsoOver r O := by
  intro V hV
  have hι : ∀ W : T.Opens, W ≤ r ⁻¹ᵁ O → IsIso ((r ⁻¹ᵁ O).ι.app W) := fun W hW =>
    (r ⁻¹ᵁ O).ι.isIso_app W (by rwa [Scheme.Opens.opensRange_ι])
  have hc : IsIso (((r ⁻¹ᵁ O).ι ≫ r).app V) := by
    rw [← morphismRestrict_ι]
    exact isoOver_of_isOpenImmersion _ (by rwa [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]) V le_rfl
  rw [Scheme.Hom.comp_app] at hc
  have h2 := hι (r ⁻¹ᵁ V) (r.preimage_mono hV)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h2 hc
end GlobalTheory.CompHS
