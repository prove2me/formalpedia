-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.isExpSer_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:19.33329+00:00
-- url     : https://prove2.me/submissions/20df85a7-0368-4ab5-bd32-40a217c2b968

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_e2.hex_db.Thm_GlobalTheory_PDA_IsExpSer_mul
import Theorems.hex_01.hex_d2.Thm_GlobalTheory_PDA_isExpSer_one
import Theorems.hex_66.hex_1b.Thm_GlobalTheory_PDA_PDPoly_isExpSer_expTerm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (c : ℕ →₀ B) : IsExpSer (c.prod Q.expTerm) :=
  Finset.prod_induction _ IsExpSer (fun _ _ ↦ IsExpSer.mul) isExpSer_one fun k _ ↦ Q.isExpSer_expTerm k (c k)
end PDPoly
end GlobalTheory.PDA
