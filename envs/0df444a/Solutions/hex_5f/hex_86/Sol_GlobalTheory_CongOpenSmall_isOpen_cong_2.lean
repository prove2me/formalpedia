-- Prove2me | solution 2 for GlobalTheory.CongOpenSmall.isOpen_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:24:50.690273+00:00
-- url     : https://prove2.me/submissions/8d486f4b-593a-4420-b4c3-1069baab4d04

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_d5.hex_2c.Thm_GlobalTheory_CongOpenSmall_cong_mem_nhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
namespace GlobalTheory.CongOpenSmall
theorem _root_.solution (t : w.adicCompletionIntegers E) (ht : (t : w.adicCompletion E) ≠ 0) :
    IsOpen (cong w a t : Set (GL (Fin a) (w.adicCompletion E))) :=
  Subgroup.isOpen_of_mem_nhds _ (cong_mem_nhds t ht)
end GlobalTheory.CongOpenSmall
