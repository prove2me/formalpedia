-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.tens_univ_uniq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:51.968529+00:00
-- url     : https://prove2.me/submissions/79d00966-d1d0-4144-913c-04d1123d55ad

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_61.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistCupPairingOfTensorAndResolutionPro
import Definitions.hex_80.hex_2c.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductLeibnizOfSeparated
import Definitions.hex_ad.hex_b2.Def_Development_EtaleCohomology_TateTwists_TensorLocallyBijectiveHolds
import Definitions.hex_0c.hex_f0.Def_Development_EtaleCohomology_TateTwists_TwpairTensUnivPf
import Theorems.hex_68.hex_6f.Thm_LateralTheory_EtaleFoundations_lift_comp_eq
import Theorems.hex_99.hex_97.Thm_LateralTheory_EtaleFoundations_EtaleTensorTripleProductLeibnizSeparated_loc_mono
import Theorems.hex_88.hex_4a.Thm_LateralTheory_EtaleFoundations_TensLocbij_loc_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hsep : LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.SecSep) : twpair_tens_univ_uniq := by
  intro R _ I J K τ hτ I' J' K' ν f g u u' hu hu'
  ext w U y
  apply hsep R (K'.X w) U.unop
  refine TensLocbij.loc_mono (hτ.1 U.unop w y) ?_
  rintro V r ⟨x, hx⟩
  rw [secmap_res, secmap_res, ← hx]
  exact lift_comp_eq τ ν f g u u' hu hu' V w x
end LateralTheory.EtaleFoundations
