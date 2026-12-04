-- Prove2me | solution 1 for GlobalTheory.HatNF.MulRelActual.commute_mkP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:25:56.27397+00:00
-- url     : https://prove2.me/submissions/6b99f9bf-bad2-46a8-8c99-72ebb317113c

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_c0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormActualOperatorsAlgebraicHypothesesStatement
import Definitions.hex_ae.hex_db.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialPairConstantsPointwiseAdjointBoundedStatement
import Definitions.hex_11.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EulerDerivMultipliersCommuteCoordOpsStatement
import Definitions.hex_12.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormalFormEntriesCommutatorMultiplierStatement
import Definitions.hex_bf.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConnectionMulRelOfEntryRelationsStatement
import Definitions.hex_18.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialMultipliersSatisfyNormalFormRelations
import Theorems.hex_46.hex_fd.Thm_GlobalTheory_HatNF_MulRelActual_mkPair_mul_mkPair
import Theorems.hex_d6.hex_e5.Thm_GlobalTheory_HatNF_MulRelActual_mkPair_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_d6.hex_99.Thm_Formalism_FourierDecayAlt_P_Qx8_mkPair_mul_mkPair
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.MulRelActual
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.HatNF.MulRelActual
theorem _root_.solution {a b w : Module.End ℂ V} (ha : Commute a w) (hb : Commute b w) :
    Commute (Q.mkP a b) (Q.mkP w w) := by
  change Q.mkP a b * Q.mkP w w = Q.mkP w w * Q.mkP a b
  rw [mkPair_mul_mkPair, mkPair_mul_mkPair]
  exact mkPair_congr ha.eq hb.eq.symm
end GlobalTheory.HatNF.MulRelActual
