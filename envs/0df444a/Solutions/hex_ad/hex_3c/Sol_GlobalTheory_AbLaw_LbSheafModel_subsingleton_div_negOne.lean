-- Prove2me | solution 1 for GlobalTheory.AbLaw.LbSheafModel.subsingleton_div_negOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:52.555328+00:00
-- url     : https://prove2.me/submissions/58420def-e5c6-4a94-ab00-3c0a611a4d88

import Mathlib
import Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
import Definitions.hex_ea.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_NotExistsOfSubsingleton
import Theorems.hex_d2.hex_df.Thm_GlobalTheory_AbLaw_LbSheafModel_hom_ext_one
import Theorems.hex_96.hex_96.Thm_GlobalTheory_LB_SheafModel_negOne_isLB
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_LB_SheafModel_subsingleton_negOne
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.LbSheafModel
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
open Geo.Tor
variable (R : Type) [CommRing R] [IsDomain R]
namespace GlobalTheory.AbLaw.LbSheafModel
theorem _root_.solution :
    Subsingleton (LB.Sec (LB.div (SheafModel.negOne R) (Inh.trivLB (PSpace R 1)))) := by
  rw [(lbSheaf.secEquivHom (Inh.trivLB_isLB _) (SheafModel.negOne_isLB R)).subsingleton_congr]
  refine ⟨fun φ ψ => (cancel_epi (trivIso _).hom).1 (hom_ext_one ?_)⟩
  exact (SheafModel.subsingleton_negOne R).elim _ _
end GlobalTheory.AbLaw.LbSheafModel
