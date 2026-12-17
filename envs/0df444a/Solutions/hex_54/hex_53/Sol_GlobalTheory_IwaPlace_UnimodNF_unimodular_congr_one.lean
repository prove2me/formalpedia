-- Prove2me | solution 1 for GlobalTheory.IwaPlace.UnimodNF.unimodular_congr_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:55:17.419318+00:00
-- url     : https://prove2.me/submissions/8c90ee84-af77-49e0-8df2-c4484779e95d

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceComapUnitarySupported
import Definitions.hex_ee.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittLeviTransvectionMemCompactAtPlace
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_46.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralTraceIdempotentAtTamePlace
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_49.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjFixedIntegralIsUnitOrIdemSubUnitStatement
import Definitions.hex_69.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormOfConjFixedUnitTamePlaceStatement
import Definitions.hex_c6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnimodularHermitianCongrOneAtTamePlace
import Theorems.hex_be.hex_f1.Thm_GlobalTheory_IwaPlace_UnimodNF_exists_congr_one
import Theorems.hex_6b.hex_46.Thm_P2M_GlobalTheory_IwaPlace_UnimodNF_intAt_zero__1aa11bf6526c
import Theorems.hex_e0.hex_78.Thm_P2M_GlobalTheory_IwaPlace_UnimodNF_intAt_neg__070dc6ff16b0
import Theorems.hex_bf.hex_0f.Thm_P2M_GlobalTheory_IwaPlace_UnimodNF_cA_mem_intAt__6e3fe05e8e8b
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_23.hex_5c.Thm_GlobalTheory_IwaPlace_SdComap_intAt_add
import Theorems.hex_50.hex_03.Thm_GlobalTheory_IwaPlace_SdComap_intAt_mul
import Theorems.hex_af.hex_24.Thm_GlobalTheory_IwaPlace_exists_trace_one_at_tame
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_3f.hex_fc.Thm_GlobalTheory_T_conjFixed_integral_isUnit_or_idem_sub_unit
import Theorems.hex_69.hex_7f.Thm_GlobalTheory_T_exists_norm_of_conjFixed_unit_tamePlace
import Theorems.hex_09.hex_db.Thm_P2M_GlobalTheory_GO_ChRoot_intAt_zero__c9034104c4ed
import Theorems.hex_89.hex_0e.Thm_PI_TwNormLat_W_intAt_add
import Theorems.hex_1c.hex_c2.Thm_PI_TwNormLat_W_intAt_mul
import Theorems.hex_4e.hex_e8.Thm_PI_UnitaryGroupMassFormula_HermDefON_exists_congr_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.UnimodNF
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}
namespace GlobalTheory.IwaPlace.UnimodNF
theorem _root_.solution : ∀ (D : D7) (v : Pl D) (ε : AE D) (n : ℕ) (H : Matrix (Fin n) (Fin n) (AE D)), Tame D v → ε * ε = ε → cA D ε = ε → ε ∈ intAt D (· = v) → (∀ a, a ∈ idAt D (· = v) ↔ ε * a = a) → (∀ i j, H i j ∈ intAt D (· = v)) → (∀ i j, cA D (H i j) = H j i) → (∃ H' : Matrix (Fin n) (Fin n) (AE D), (∀ i j, H' i j ∈ intAt D (· = v)) ∧ H * H' = ε • (1 : Matrix (Fin n) (Fin n) (AE D))) → ∃ P P' : Matrix (Fin n) (Fin n) (AE D), (∀ i j, P i j ∈ intAt D (· = v)) ∧ (∀ i j, P' i j ∈ intAt D (· = v)) ∧ P * P' = ε • (1 : Matrix (Fin n) (Fin n) (AE D)) ∧ P' * P = ε • (1 : Matrix (Fin n) (Fin n) (AE D)) ∧ adj P * (H * P) = ε • (1 : Matrix (Fin n) (Fin n) (AE D)) := by
  intro D v ε n H htame hεε hεc hεI hε hHI hherm hinv
  exact exists_congr_one (hid := hεε) (O := intAt D (· = v)) (intAt_zero' _)
    (fun a ha b hb => GlobalTheory.IwaPlace.SdComap.intAt_add ha hb) (fun a ha => intAt_neg' ha)
    (fun a ha b hb => GlobalTheory.IwaPlace.SdComap.intAt_mul ha hb) hεI (cA D) (fun z => Formalism.L2.Theta.cA_cA z)
    (fun a ha => cA_mem_intAt' ha) hεc (fun a ha => (hε a).1 ha.1)
    (GlobalTheory.T.conjFixed_integral_isUnit_or_idem_sub_unit D v ε htame hεε hεc hεI hε)
    (GlobalTheory.IwaPlace.exists_trace_one_at_tame D v ε hεε hεc hεI hε htame)
    (GlobalTheory.T.exists_norm_of_conjFixed_unit_tamePlace D v ε htame hεε hεc hεI hε) H hHI hherm hinv
end GlobalTheory.IwaPlace.UnimodNF
