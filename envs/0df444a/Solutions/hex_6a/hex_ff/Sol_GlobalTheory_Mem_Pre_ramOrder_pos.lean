-- Prove2me | solution 1 for GlobalTheory.Mem.Pre.ramOrder_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:49:46.102096+00:00
-- url     : https://prove2.me/submissions/77159702-ca6c-441a-ae63-7501462c436b

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield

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
open GlobalTheory.Mem.Pre
variable (B : Pre)
namespace GlobalTheory.Mem.Pre
theorem _root_.solution : 0 < B.ramOrder := by
  unfold ramOrder
  refine Nat.mul_pos (Nat.mul_pos (by norm_num) (Finset.prod_pos fun l hl => ?_)) B.host.hyp.1.pos
  exact (Nat.prime_of_mem_primeFactors hl).pos
end GlobalTheory.Mem.Pre
