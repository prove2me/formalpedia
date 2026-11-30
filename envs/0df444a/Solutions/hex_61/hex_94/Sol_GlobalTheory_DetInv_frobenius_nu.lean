-- Prove2me | solution 1 for GlobalTheory.DetInv.frobenius_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:36:14.251618+00:00
-- url     : https://prove2.me/submissions/3bd76993-5ec1-4ed9-a3dd-c24ca2a89d09

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistedDivisibility
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_1e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltIsDomainValuationRing
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XiMuAssociatedOfPrimitiveRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) :
    WittVector.frobenius (nu ε) = mu ε := by
  unfold nu mu root
  rw [map_sub, map_one, WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller,
    frobenius_apply_frobeniusEquiv_symm]
end GlobalTheory.DetInv
