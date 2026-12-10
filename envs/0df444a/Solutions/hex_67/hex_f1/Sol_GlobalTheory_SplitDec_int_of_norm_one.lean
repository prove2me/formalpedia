-- Prove2me | solution 1 for GlobalTheory.SplitDec.int_of_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:18:40.987855+00:00
-- url     : https://prove2.me/submissions/ec3aad9a-f904-4e1a-a9e6-b57dc3eb6447

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Definitions.hex_c9.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StrongApproximationDecomposition
import Theorems.hex_06.hex_b0.Thm_Formalism_FourierDecayAlt_P_JFxE_ev_mul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2a.hex_70.Thm_Formalism_FourierDecayAlt_P_S6x3_exists_delta
import Theorems.hex_6e.hex_8d.Thm_Formalism_L2_Col_GSD_exists_delta
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_19.hex_9d.Thm_GlobalTheory_IdemSupport_delta_conj
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_IdemSupport_delta_unique
import Theorems.hex_17.hex_38.Thm_GlobalTheory_IdemSupport_ev_mul
import Theorems.hex_dd.hex_a5.Thm_GlobalTheory_IdemSupport_exists_delta
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_28.hex_7b.Thm_GlobalTheory_InfAdeleCM_exists_delta
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDec
open GlobalTheory.IdemSupport
variable {D : D7}
variable {Φ : AE D →+* FiniteAdeleRing (𝓞 D.host.E) D.host.E} (hΦ : Comp D Φ)
include hΦ
namespace GlobalTheory.SplitDec
theorem _root_.solution {x : AE D} (hx : cA D x * x = 1) {P : HeightOneSpectrum (𝓞 D.host.E)} (hP : cP P = P) :
    Φ x P ∈ P.adicCompletionIntegers D.host.E := by
  obtain ⟨δ, hδ⟩ := exists_delta hΦ P
  have hc : cA D δ = δ := by
    have := delta_conj hΦ hδ
    rw [hP] at this
    exact delta_unique hΦ this hδ
  have h1 : Φ (cA D x) P * Φ x P = 1 := by
    rw [← ev_mul, hx, map_one]; rfl
  rcases (P.adicCompletionIntegers D.host.E).mem_or_inv_mem (Φ x P) with h | h
  · exact h
  · rw [← eq_inv_of_mul_eq_one_left h1] at h
    have h2 : finPart D (δ * cA D x) ∈ intAE D := (hΦ.int _).2 fun Q => by
      rw [ev_mul]
      by_cases hQ : Q = P
      · subst hQ; rw [hδ.2.1, one_mul]; exact h
      · rw [hδ.2.2 Q hQ, zero_mul]; exact zero_mem _
    have h3 := (hΦ.int _).1 (finPart_cA_mem h2) P
    rwa [map_mul (cA D), hc, cA_cA, ev_mul, hδ.2.1, one_mul] at h3
end GlobalTheory.SplitDec
