-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.T_not_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:31.509011+00:00
-- url     : https://prove2.me/submissions/17a14f97-8c7b-4a3a-a74f-1de4b38cd3b4

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_3d.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_norm_congr_one
import Theorems.hex_78.hex_04.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_jacobi_neg_eq_one
import Theorems.hex_13.hex_dd.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pa_ne_of_dvd_of_congr
import Theorems.hex_3f.hex_5b.Thm_Formalism_BasicNotions_Host_hypOdd
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_33.hex_cc.Thm_Formalism_HC_HostRaw_sixteen_dvd_QS
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f8.hex_df.Thm_P2M_Formalism_BasicNotions_primeClass_eq_splitK_iff__e0d20d268f0e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (D : D7) (u : D.what₂.Word) : ¬ InertK D (D.mem u).A.T := by
  obtain ⟨π, -, hn, hc⟩ := D.T_norm u
  have hcg := pa_norm_congr_one D.host.conj (D.mem u).A.T _ π hn hc
  have hT := (D.mem u).A.T_prime
  have hN : ¬ (D.mem u).A.T ∣ D.host.condN := fun hdv =>
    pa_ne_of_dvd_of_congr hcg (hdv.trans ⟨(D.host.g 0 * D.host.g 1) ^ 2, rfl⟩) hT.one_lt.ne' rfl
  have hj : jacobiSym (-(D.host.d : ℤ)) (D.mem u).A.T = 1 := by
    refine pa_jacobi_neg_eq_one D.host.d _ (D.host.hypOdd.2.1.odd_of_ne_two D.host.hypOdd.2.2.2.2) (Dvd.dvd.trans ?_ hcg)
    obtain ⟨c, hc16⟩ := D.host.toHostRaw.sixteen_dvd_QS
    have hc16' : D.host.QS = 16 * c := hc16
    exact ⟨((4 * c * D.host.q * (D.host.g 0 * D.host.g 1) ^ 2 : ℕ) : ℤ), by rw [hc16']; push_cast; ring⟩
  have hcl : D.host.cls (D.mem u).A.T = PrimeClass.splitK :=
    (primeClass_eq_splitK_iff' hT).2 ⟨hN, hj⟩
  rintro (h | h) <;> rw [hcl] at h <;> cases h
end Formalism.L2.GlobalTheoryTheory.Loss
