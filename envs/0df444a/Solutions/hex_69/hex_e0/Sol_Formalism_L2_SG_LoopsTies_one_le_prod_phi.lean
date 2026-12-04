-- Prove2me | solution 1 for Formalism.L2.SG.LoopsTies.one_le_prod_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:12:54.908312+00:00
-- url     : https://prove2.me/submissions/4f3c65e8-7f0d-4650-aeb0-fa206b4cccbe

import Mathlib
import Definitions.hex_02.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsFinal
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_d3.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdMaxGzInvLe
import Definitions.hex_ab.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsEv
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_a3.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfDetProduct
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Theorems.hex_03.hex_89.Thm_Formalism_L2_SG_LoopsTies_rhoF_eq
import Theorems.hex_37.hex_72.Thm_Formalism_FourierDecayAlt_P_Jx2_rd_pos
import Theorems.hex_48.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx3_rd_pos
import Theorems.hex_a8.hex_50.Thm_Formalism_FourierDecayAlt_P_Jx4_rd_pos
import Theorems.hex_36.hex_32.Thm_Formalism_FourierDecayAlt_P_Jx7_rd_pos
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6e.hex_23.Thm_Formalism_FourierDecayAlt_P_S6x2_rd_pos
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_03.hex_c5.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_prod_sq_ge
import Theorems.hex_04.hex_f8.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_rd_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_40.hex_b0.Thm_Formalism_MainNotions_InterlacingSignCuts_prod_places
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6b.hex_41.Thm_P2M_Formalism_FourierDecayAlt_Q_EabGlW_hsq__e5d4b9ac7468
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf Formalism.L2.SG.LoopsFinal Formalism.L2.SG.NGCut.LeadingMinorIntegrality
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.SG.LoopsTies
theorem _root_.solution (a b : Fin (D.R.rS + 1)) (o : 𝓞 D.host.E)
    (ho : o ∈ dI D ^ ((D.R.rS - (a : ℕ)) + (D.R.rS - (b : ℕ)))) (h0 : (o : D.host.E) ≠ 0) :
    1 ≤ ∏ τ, ‖phiAB a b (o : D.host.E) τ‖ := by
  set n := (D.R.rS - (a : ℕ)) + (D.R.rS - (b : ℕ)) with hn
  have hrd := rd_pos (D := D)
  have hsq := prod_sq_ge n o ho h0
  have h2 : ∏ w : InfinitePlace D.host.E, w (o : D.host.E) ^ 2 = ∏ τ, ‖embS D τ (o : D.host.E)‖ ^ 2 := by
    rw [Formalism.MainNotions.InterlacingSignCuts.prod_places D]
    rfl
  rw [h2] at hsq
  set P := ∏ τ, ‖embS D τ (o : D.host.E)‖ with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hsq' : ((D.host.rdE ^ D.R.f) ^ n) ^ 2 ≤ P ^ 2 := by
    have e1 : ((D.host.rdE ^ D.R.f) ^ n) ^ 2 = (D.host.rdE ^ D.R.f) ^ (2 * n) := by rw [← pow_mul, mul_comm]
    have e2 : P ^ 2 = ∏ τ, ‖embS D τ (o : D.host.E)‖ ^ 2 := by rw [hP, Finset.prod_pow]
    rw [e1, e2]; exact hsq
  have hPge : (D.host.rdE ^ D.R.f) ^ n ≤ P := by
    have h := Real.sqrt_le_sqrt hsq'
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hP0] at h
  have hρ : rhoF D a * rhoF D b = (D.host.rdE ^ n)⁻¹ := by
    rw [rhoF_eq, rhoF_eq, ← mul_inv, ← pow_add]
  have hρ0 : 0 ≤ rhoF D a * rhoF D b := by rw [hρ]; positivity
  have e1 : ∀ τ, ‖phiAB a b (o : D.host.E) τ‖ = (rhoF D a * rhoF D b) * ‖embS D τ (o : D.host.E)‖ := by
    intro τ
    show ‖((rhoF D a * rhoF D b : ℝ) : ℂ) * embS D τ (o : D.host.E)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ0]
  rw [Finset.prod_congr rfl fun τ _ => e1 τ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    D.what₂.card_Tau, ← hP, hρ]
  have hpos : 0 < (D.host.rdE ^ n)⁻¹ ^ D.R.f := by positivity
  calc (1 : ℝ) = (D.host.rdE ^ n)⁻¹ ^ D.R.f * (D.host.rdE ^ D.R.f) ^ n := by
        rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm n D.R.f, inv_mul_cancel₀ (by positivity)]
    _ ≤ (D.host.rdE ^ n)⁻¹ ^ D.R.f * P := mul_le_mul_of_nonneg_left hPge hpos.le
end Formalism.L2.SG.LoopsTies
