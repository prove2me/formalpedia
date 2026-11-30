-- Prove2me | solution 1 for LateralTheory.E.LeafIntClosureAlgPf.LeafIntClosureAlg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:13:50.707136+00:00
-- url     : https://prove2.me/submissions/2fd69bea-1ee8-4c63-89e2-07beaf95210b

import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
import Definitions.hex_56.hex_06.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_Integral
import Definitions.hex_a1.hex_ff.Def_Development_EtaleCohomology_EtaleSheaves_LeafIntClosureAlgPf
import Theorems.hex_4b.hex_e4.Thm_LateralTheory_E_LeafIntClosureAlgPf_isFractionRing_intClosure
import Theorems.hex_ee.hex_ae.Thm_LateralTheory_E_LeafIntClosureAlgPf_isIntegrallyClosed_intClosure
import Theorems.hex_ad.hex_a4.Thm_LateralTheory_E_LeafIntClosureAlgPf_ringKrullDim_intClosure
import Theorems.hex_c8.hex_0a.Thm_LateralTheory_E_LeafIntClosureAlgPf_finiteType_intCl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LeafIntClosureAlgPf
open LateralTheory.E.LeafNormalModelPf
variable {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L]
namespace LateralTheory.E.LeafIntClosureAlgPf
theorem _root_.solution (h : LeafIntClFinite) : LeafIntClosureAlg := by
  intro Ω L _ _ _ u hu hfd
  refine ⟨finiteType_intCl u (h Ω L u hu hfd), ?_, ?_, ?_⟩
  · exact isIntegrallyClosed_intClosure Ω u
  · exact ringKrullDim_intClosure u hu
  · exact isFractionRing_intClosure Ω u
end LateralTheory.E.LeafIntClosureAlgPf
