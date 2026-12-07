-- Prove2me | solution 1 for GlobalTheory.TheoremBTB.cBnum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:50:09.710312+00:00
-- url     : https://prove2.me/submissions/236c072f-7ddc-4bcb-87e7-02fd3b08b91c

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_d8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JumpWindowAndBlockExponentOfEmbeddings
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_1c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationLtOneIffNorm
import Definitions.hex_81.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankLeOfSubsetClosureRange
import Definitions.hex_6c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicValNatFinrankKs
import Definitions.hex_55.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionOfLocalTheoremHypWStatement
import Definitions.hex_de.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeightsoundQdPlacesUniformConst
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_23.hex_f5.Thm_GlobalTheory_MemLoc_TPhi_log_pow
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TheoremBTB
namespace GlobalTheory.TheoremBTB
theorem _root_.solution (l t n r : ℕ) (b : ℝ) (hl : 3 ≤ l) (ht : 1 ≤ t) (hn : 1 ≤ n) (hr : 1 ≤ r) (hb : 1 < b)
    (hL : 1 < Real.log b) :
    (GlobalTheory.HubLoc.cBnum l ⌊2 * b⌋₊ t (4 * n * (r + t)) : ℝ) ≤
      60 * (t : ℝ) * ((2 * n : ℕ) : ℝ) * ((r : ℝ) + (t : ℝ)) * Real.log b := by
  set L := Real.log b with hLdef
  set lam := Nat.log l (2 * ⌊2 * b⌋₊) with hlam
  have hfl2 : 2 ≤ ⌊2 * b⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hpow : l ^ lam ≤ 2 * ⌊2 * b⌋₊ := Nat.pow_log_le_self l (by omega)
  have h3pow : 3 ^ lam ≤ l ^ lam := Nat.pow_le_pow_left hl lam
  have hfb : ((⌊2 * b⌋₊ : ℕ) : ℝ) ≤ 2 * b := Nat.floor_le (by linarith)
  have h3R : (3 : ℝ) ^ lam ≤ 4 * b := by
    have : ((3 ^ lam : ℕ) : ℝ) ≤ ((2 * ⌊2 * b⌋₊ : ℕ) : ℝ) := by exact_mod_cast h3pow.trans hpow
    push_cast at this
    linarith
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have hlamL : (lam : ℝ) ≤ 4 * L := by
    have h1 : Real.log ((3 : ℝ) ^ lam) ≤ Real.log (4 * b) := Real.log_le_log (by positivity) h3R
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : (lam : ℝ) ≤ (lam : ℝ) * Real.log 3 := by
      have : (0 : ℝ) ≤ lam := by positivity
      nlinarith
    linarith
  unfold GlobalTheory.HubLoc.cBnum
  rw [← hlam]
  push_cast
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlam0 : (0 : ℝ) ≤ lam := by positivity
  set P : ℝ := (t : ℝ) * (2 * n) * (r + t) with hP
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ (2 * n) * (r + t) := by nlinarith
    nlinarith
  have hA : 3 + (lam : ℝ) + 3 ≤ 10 * P * L := by nlinarith
  have hB : 4 * (t : ℝ) + 3 * t ≤ 7 * P * L := by
    have : (t : ℝ) ≤ P := by
      have : (1 : ℝ) ≤ (2 * n) * (r + t) := by nlinarith
      nlinarith
    nlinarith
  have hC : (t : ℝ) * (4 * n * (r + t) * (4 + 2 * lam)) ≤ 24 * P * L := by
    have h4 : (4 : ℝ) + 2 * lam ≤ 12 * L := by linarith
    have hq : (0 : ℝ) ≤ (t : ℝ) * (4 * n * (r + t)) := by positivity
    calc (t : ℝ) * (4 * n * (r + t) * (4 + 2 * lam)) = ((t : ℝ) * (4 * n * (r + t))) * (4 + 2 * lam) := by ring
      _ ≤ ((t : ℝ) * (4 * n * (r + t))) * (12 * L) := mul_le_mul_of_nonneg_left h4 hq
      _ = 24 * P * L := by rw [hP]; ring
  have hPL : 0 ≤ P * L := by positivity
  nlinarith
end GlobalTheory.TheoremBTB
