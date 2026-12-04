-- Prove2me | solution 1 for GlobalTheory.CompHS.restr_injective_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:53:36.723706+00:00
-- url     : https://prove2.me/submissions/1dc88321-4689-4912-95db-a8b594a618c4

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_be.hex_85.Thm_GlobalTheory_Vanishing_H0_germ_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution [IsReduced Y] (h : O' ≤ O) (hd : Dense (O' : Set Y)) :
    Function.Injective (restr h : H0 p B O → H0 p B O') := by
  have ext : ∀ f g : H0 p B O, (∀ i, f.loc i = g.loc i) → f = g := fun f g e => Subtype.ext (funext e)
  have ext2 : ∀ f g : H0 p B O, (∀ i z (hz : z ∈ O) (hi : z ∈ B.U i), germ i z hz hi f = germ i z hz hi g) → f = g :=
    fun f g e => ext f g fun i => fun_ext_ger fun z hz =>
      (germ_apply i z hz.1 hz.2 f).symm.trans ((e i z hz.1 hz.2).trans (germ_apply i z hz.1 hz.2 g))
  refine (injective_iff_map_eq_zero (restr h : H0 p B O →ₗ[k] H0 p B O')).2 fun f hf => ext2 f 0 fun i => ?_
  have h0 : f.loc i = 0 := by
    apply eq_zero_of_basicOpen_eq_bot
    refine eq_bot_iff.2 fun x hx => ?_
    obtain ⟨w, hw1, hw2⟩ := hd.inter_open_nonempty _ (Y.basicOpen (f.loc i)).isOpen ⟨x, hx⟩
    have hwW : w ∈ O ⊓ B.U i := Y.basicOpen_le _ hw1
    have hu : IsUnit (ger w hwW (f.loc i)) := (Y.mem_basicOpen (f.loc i) w hwW).1 hw1
    have e : ger w hwW (f.loc i) = 0 :=
      (germ_apply i w hwW.1 hwW.2 f).symm.trans ((germ_restr h i w hw2 hwW.2 f).symm.trans (by rw [hf, map_zero]))
    exact (not_isUnit_zero (e ▸ hu)).elim
  intro z hz hi
  rw [map_zero, germ_apply, h0, map_zero]
end GlobalTheory.CompHS
