-- Prove2me | solution 1 for GlobalTheory.Mem.Base.O_contains
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:38:15.808267+00:00
-- url     : https://prove2.me/submissions/983feef3-e0dd-42af-bef3-53d7d88cdc1f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Theorems.hex_33.hex_ba.Thm_GlobalTheory_Mem_Base_O_full

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
attribute [instance] Pre.wordFin
attribute [instance] Base.instLL Base.nfLL Base.starLL Base.galLL
open GlobalTheory.Mem.Base
variable (B : Base)
namespace GlobalTheory.Mem.Base
theorem _root_.solution (x : 𝓞 B.host.E) : ∃ y : B.O, B.OtoLL y = B.embE (x : B.host.E) :=
  B.O_full _ (B.E_le_Ks _) ((RingOfIntegers.isIntegral_coe x).map B.embE.toIntAlgHom)
end GlobalTheory.Mem.Base
