-- Prove2me | solution 2 for GlobalTheory.Mem.RayData.coe_idealUnit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:42.445801+00:00
-- url     : https://prove2.me/submissions/5aaadafd-c404-41ec-955d-bff60c1eb75e

import Mathlib
import Definitions.hex_f2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyRayDataOfNeZero
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b5.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormOneSevenOneTwo
import Definitions.hex_eb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegralOfMemRayI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayData
variable {K : Type} [Field K] [NumberField K]
theorem solution (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    (idealUnit I hI : FractionalIdeal (𝓞 K)⁰ K) = (I : FractionalIdeal (𝓞 K)⁰ K) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
