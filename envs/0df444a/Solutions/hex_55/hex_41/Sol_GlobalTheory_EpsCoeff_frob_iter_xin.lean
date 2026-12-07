-- Prove2me | solution 1 for GlobalTheory.EpsCoeff.frob_iter_xin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:17.127339+00:00
-- url     : https://prove2.me/submissions/2d49cbab-78c3-48dd-b121-8e76cc8e3be4

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_d4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerTiltMinusOnePowDivEnvelope
import Definitions.hex_58.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineThetaEqZeroIffFontaineXiElementDvd
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonSubOneDvdAinfCoeffZeroOfThetaVanishing
import Theorems.hex_a6.hex_e8.Thm_GlobalTheory_EpsCoeff_rt_pow
import Theorems.hex_77.hex_3f.Thm_GlobalTheory_EpsCoeff_frob_iter_teich
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKGal
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.EpsCoeff
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.EpsCoeff
theorem _root_.solution (ε : OCb l) (n k : ℕ) :
    (⇑(WittVector.frobenius : Ainf l →+* Ainf l))^[n + k] (xin ε n) =
      ∑ i ∈ Finset.range l, (WittVector.teichmuller l (rt ε 1 ^ (l ^ k))) ^ i := by
  rw [xin, ← RingHom.coe_pow, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, RingHom.coe_pow, frob_iter_teich, pow_add, pow_mul, add_comm n 1, rt_pow]
end GlobalTheory.EpsCoeff
