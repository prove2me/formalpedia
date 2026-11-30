-- Prove2me | solution 1 for GlobalTheory.ampBounds_uniform_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:33:23.10623+00:00
-- url     : https://prove2.me/submissions/5fa17523-db15-4084-9899-7a410e615329

import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_d7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SizesLargeOfPowerBounds
import Definitions.hex_c2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmpBoundsUniformOfInputs
import Theorems.hex_f5.hex_7e.Thm_GlobalTheory_ampConst_fam
import Theorems.hex_33.hex_70.Thm_Formalism_MainNotions_BridgeLemma_L2_decay_of_admissible
import Theorems.hex_46.hex_b3.Thm_Formalism_MainNotions_BridgeLemma_abs_bound_of_zero_decay
import Theorems.hex_c6.hex_92.Thm_Formalism_MainNotions_BridgeLemma_abs_decay_mono_constants
import Theorems.hex_3f.hex_65.Thm_Formalism_MainNotions_BridgeLemma_abs_decay_of_all_parameters
import Theorems.hex_90.hex_53.Thm_Formalism_MainNotions_BridgeLemma_constant_bound_mono
import Theorems.hex_08.hex_5c.Thm_Formalism_MainNotions_BridgeLemma_decayProp_of_l2AbsDecay
import Theorems.hex_27.hex_e7.Thm_Formalism_MainNotions_BridgeLemma_family_side_conditions_large
import Theorems.hex_bb.hex_f3.Thm_Formalism_MainNotions_BridgeLemma_family_third_fifth_items
import Theorems.hex_6f.hex_50.Thm_Formalism_MainNotions_BridgeLemma_lossStatement_of_bounds
import Theorems.hex_c4.hex_b2.Thm_Formalism_MainNotions_BridgeLemma_rank_power_le_scale_power
import Theorems.hex_da.hex_2e.Thm_Formalism_MainNotions_BridgeLemma_weightStatement_holds
import Theorems.hex_34.hex_7f.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_eight_amplitude_bounds_of_source


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
noncomputable section
open GlobalTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.S.Cnt Formalism.FourierDecayAlt
open scoped ENNReal
namespace GlobalTheory
theorem _root_.solution :
    ∀ Cg cb Cu cT CT C0 A C1 CPT CDl hilbertNinetyConstant Ca CS : ℝ, 0 ≤ hilbertNinetyConstant → 0 ≤ Ca → ∃ C C2 Ch : ℝ, 0 ≤ C ∧ 0 ≤ Ch ∧
      ∀ (eps : ℝ) (Fm : FamP eps),
      (∀ Cn, (OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.adm1 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C1 CPT)) →
      (∀ Cn, (OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.adm2 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C1 CDl)) →
      VanishingOnXAndXPlusBranching.admF5 Fm Cg cb Cu cT CT C0 → VanishingOnXAndXPlusBranching.admF9 Fm Cg cb Cu cT CT C0 C1 →
      (∀ Cn, (OwnEv Fm fun C' Cl x i => DegreeRatioUnitShiftBound (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn C1 hilbertNinetyConstant)) →
      (∀ Cn, (OwnEv Fm fun C' Cl x i => AbsAllParameters (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Cn Ca)) →
      (OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.PrimeSumLogBound (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1) →
      (OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlusBranching.adm11 (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 C1 CS) →
      VanishingOnXAndXPlusBranching.FamilyTwelfthHypothesis Fm → ∀ Cpr : ℝ, ∀ δ > 0,
      (OwnEv Fm fun C' Cl x i => VanishingOnXAndXPlus.AmplitudeBoundsConjunction (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 A C1 Cpr C C2 Ch δ) := by
  intro Cg cb Cu cT CT C0 A C1 CPT CDl hilbertNinetyConstant Ca CS hilbertNinetyConstant_pos hCa
  have hA6 : 0 ≤ 6 * Real.exp 1 * Real.pi * |A| := by positivity
  have hAA : 6 * Real.exp 1 * Real.pi * A ≤ 6 * Real.exp 1 * Real.pi * |A| :=
    mul_le_mul_of_nonneg_left (le_abs_self A) (by positivity)
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = max CPT 0 + max (CS + Cg + 2) 0 + 6 + Ca +
      6 * Real.exp 1 * Real.pi * |A| := ⟨_, rfl⟩
  obtain ⟨Ch, hChd⟩ : ∃ Ch : ℝ, Ch = max CDl 0 + 1 := ⟨_, rfl⟩
  have hm1 := le_max_right CPT 0
  have hm2 := le_max_right (CS + Cg + 2) 0
  have hm3 := le_max_left CDl 0
  have hm4 := le_max_right CDl 0
  have hC0 : 0 ≤ C := by linarith
  have hCL : max CPT 0 + max (CS + Cg + 2) 0 + 6 ≤ C := by linarith
  have hCaC : Ca ≤ C := by linarith
  have hC2 : 2 ≤ C := by linarith
  have hCA : 6 * Real.exp 1 * Real.pi * A ≤ C := by linarith
  have hCh0 : 0 ≤ Ch := by linarith
  have hChD : CDl ≤ Ch := by linarith
  have hChD1 : CDl + 1 ≤ Ch := by linarith
  refine ⟨C, 6 * C + C ^ 2 + C * Ch, Ch, hC0, hCh0, ?_⟩
  intro eps Fm h1 h2 h5 h9 hDeg hAbs h4c h11 h12 Cpr δ hδ
  have hCn0 : 0 ≤ max Cpr 0 := le_max_right _ _
  have hCpr : Cpr ≤ max Cpr 0 := le_max_left _ _
  have hCCh := mul_nonneg hC0 hCh0
  have hsq := sq_nonneg C
  have hP1 := ampConst_fam Fm Cg cb Cu cT CT C0 C1 CS h11 h12
  have h35 := family_third_fifth_items Fm Cg cb Cu cT CT C0 A C (6 * C + C ^ 2 + C * Ch) Ch hC0 hCh0
    (by linarith) (by linarith)
  unfold OwnEv at hP1 h35 h4c ⊢
  unfold VanishingOnXAndXPlusBranching.admF5 OwnEv at h5
  unfold VanishingOnXAndXPlusBranching.admF9 OwnEv at h9
  obtain ⟨a1, ha1⟩ := h1 (max Cpr 0)
  obtain ⟨a2, ha2⟩ := h2 (max Cpr 0)
  obtain ⟨a5, ha5⟩ := h5
  obtain ⟨a9, ha9⟩ := h9 (max Cpr 0)
  obtain ⟨aD, haD⟩ := hDeg (max Cpr 0)
  obtain ⟨aA, haA⟩ := hAbs (max Cpr 0)
  obtain ⟨ac, hac⟩ := h4c
  obtain ⟨aP, haP⟩ := hP1
  obtain ⟨a35, ha35⟩ := h35
  obtain ⟨a6, ha6⟩ := family_side_conditions_large Fm C δ hδ
  obtain ⟨a9s, ha9s⟩ := rank_power_le_scale_power Fm hilbertNinetyConstant hilbertNinetyConstant_pos
  refine ⟨|Fm.x1| + 1 + |a1| + |a2| + |a5| + |a9| + |aD| + |aA| + |ac| + |aP| + |a35| + |a6| + |a9s|,
    fun x hx i => ?_⟩
  have b1 := le_abs_self a1
  have b2 := le_abs_self a2
  have b5 := le_abs_self a5
  have b9 := le_abs_self a9
  have bD := le_abs_self aD
  have bA := le_abs_self aA
  have bc := le_abs_self ac
  have bP := le_abs_self aP
  have b35 := le_abs_self a35
  have b6 := le_abs_self a6
  have b9s := le_abs_self a9s
  have bx := le_abs_self Fm.x1
  have n1 := abs_nonneg a1
  have n2 := abs_nonneg a2
  have n5 := abs_nonneg a5
  have n9 := abs_nonneg a9
  have nD := abs_nonneg aD
  have nA := abs_nonneg aA
  have nc := abs_nonneg ac
  have nP := abs_nonneg aP
  have n35 := abs_nonneg a35
  have n6 := abs_nonneg a6
  have n9s := abs_nonneg a9s
  have nx := abs_nonneg Fm.x1
  have hx1 : Fm.x1 < x := by linarith
  have A1 := ha1 x (by linarith) i
  have A2 := ha2 x (by linarith) i
  have A5 := ha5 x (by linarith) i
  have A9 := ha9 x (by linarith) i
  have AD := haD x (by linarith) i
  have AA := haA x (by linarith) i
  have Ac := hac x (by linarith) i
  have AP := haP x (by linarith) i
  have A35 := ha35 x (by linarith) i
  have S6 := ha6 x (by linarith) hx1 i
  have S9 := ha9s x (by linarith) hx1 i
  apply VanishingOnXAndXPlus.eight_amplitude_bounds_of_source
  have Q1 := constant_bound_mono (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 C1 (CS + Cg + 2) C
    (by linarith [le_max_left (CS + Cg + 2) 0]) AP
  have Q2 := weightStatement_holds (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 A (max Cpr 0) C1 CPT
    (CS + Cg + 2) C hCn0 hCL A1 AP
  have Dec0 := abs_decay_of_all_parameters (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 A (max Cpr 0) C1 CDl hilbertNinetyConstant 0 Ca Ch
    hCn0 hCn0 hCa hilbertNinetyConstant_pos hCh0 hChD1 S9 A2 A9 AD AA
  have DecP := abs_decay_of_all_parameters (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 A (max Cpr 0) C1 CDl hilbertNinetyConstant Cpr Ca
    Ch hCn0 hCpr hCa hilbertNinetyConstant_pos hCh0 hChD1 S9 A2 A9 AD AA
  have Q4 := abs_bound_of_zero_decay (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 A C1 C Ch
    (abs_decay_mono_constants (Fm.D x i) (Fm.L x i) hCa hCaC le_rfl Dec0)
  have L2D := L2_decay_of_admissible (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 A (max Cpr 0) C1 CPT CDl
    (CS + Cg + 2) Cpr C Ch hCn0 hCpr hCL hCh0 hChD A1 A2 AP
  have Q6 := lossStatement_of_bounds (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 A C1 C C δ hC2 le_rfl S6.1 S6.2 hCA
    A5 Q2 Q4
  have Q7 := decayProp_of_l2AbsDecay (Fm.D x i) (Fm.L x i) _ _ Cg cb Cu cT CT C0 A C1 Cpr C C Ch δ hC2 le_rfl S6.1
    S6.2 hCA A5 L2D (abs_decay_mono_constants (Fm.D x i) (Fm.L x i) hCa hCaC le_rfl DecP)
  exact ⟨Q1, Q2, A35.1, Q4, Ac, A35.2, Q6, Q7⟩
end GlobalTheory
