-- Prove2me | solution 1 for GlobalTheory.MomN.Bridge.lamA_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:05:34.457023+00:00
-- url     : https://prove2.me/submissions/200a85e2-8ed2-4fa0-ade8-0e09dfd80aa3

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_1f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDualBasisOfUnimodularLatticeAtPrimeStatement
import Definitions.hex_e2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetsAreBoundedMeasureMomentsPadicIntMatrixChange
import Definitions.hex_ee.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsOfSpanImagQuadraticStatement
import Definitions.hex_48.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasureEqOfMoments
import Definitions.hex_86.hex_45.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentMeasureNormLeOneIffLatticeIntegral
import Theorems.hex_d2.hex_53.Thm_GlobalTheory_MomN_Bridge_lamA_eq
import Theorems.hex_76.hex_18.Thm_GlobalTheory_MomN_Bridge_natCast_mem_Qbar
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Ker.JMB
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.Bridge
variable {g : ℕ}
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomN.Bridge
theorem _root_.solution (ι : ℂ ≃+* ℂ_[q]) (lam : Qbar →+* ℂ_[q]) (hι : ∀ z : Qbar, ι (z : ℂ) = lam z) (s : ℕ) :
    lamA lam (s : ℂ) = (s : ℂ_[q]) := by
  rw [lamA_eq ι lam hι _ (natCast_mem_Qbar s), map_natCast]
end GlobalTheory.MomN.Bridge
