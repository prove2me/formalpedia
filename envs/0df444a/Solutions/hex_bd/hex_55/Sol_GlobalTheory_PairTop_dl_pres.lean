-- Prove2me | solution 1 for GlobalTheory.PairTop.dl_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:05:11.91873+00:00
-- url     : https://prove2.me/submissions/35963a9e-1d86-4b93-a73e-0216e20c2d7c

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_1b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgZpMapOfAlgebraic
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowUnique
import Definitions.hex_ec.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLogDerivQExpansionModPrimePowOfTranslation
import Definitions.hex_80.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalSeriesCongIffCoeffAndIsUnit
import Definitions.hex_7b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvOfFintype
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Geofix
import Definitions.hex_3d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLocalValueOfQuotientAddOfCommonDenominator
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IoConstOfMem
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
import Definitions.hex_58.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelLogCoordsStatement
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveExpansionQuotientLevelOne
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesNotZeroDivisorModPrimePow
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Definitions.hex_50.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulOfIsPrimitiveIntegralHahnGauss
import Definitions.hex_e4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemTranslationInvariantSubfieldIffExponents
import Definitions.hex_a5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitEdgeClassKummerDlogCongruence
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_7d.hex_4d.Thm_GlobalTheory_DlEx_intA_mul
import Theorems.hex_10.hex_c5.Thm_GlobalTheory_DlEx_intA_sub
import Theorems.hex_69.hex_92.Thm_GlobalTheory_DlEx_intA_theta
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_DlEx_sp_mul
import Theorems.hex_a3.hex_1c.Thm_GlobalTheory_DlEx_sp_sub
import Theorems.hex_6e.hex_a0.Thm_GlobalTheory_DlEx_sp_theta
import Theorems.hex_b5.hex_5e.Thm_GlobalTheory_Glue_KTExp_mem_KT_iff
import Theorems.hex_de.hex_33.Thm_GlobalTheory_Glue_Prim_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ce.hex_8d.Thm_GlobalTheory_KumDlog_IsDer_adjoin
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_QFam_QAllSubring_mul
import Theorems.hex_6f.hex_87.Thm_GlobalTheory_QFam_QConj_mul
import Theorems.hex_02.hex_07.Thm_GlobalTheory_SiegTwo_Form_mul
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul
import Theorems.hex_b3.hex_74.Thm_GlobalTheory_exists_prim_frac_level_one
import Theorems.hex_4f.hex_39.Thm_GlobalTheory_prim_inv_mod_pow
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PairTop
open GlobalTheory.DlEx
namespace GlobalTheory.PairTop
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε)
    (hj : ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ X.an X.jK = (φ : Mero)) (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω)
    (hl : ((l : ℕ) : Ω) ∈ A.nonunits) (n L : ℕ) (f : X.K) (hL : 0 < L) (hf : f ≠ 0) (hfK : f ∈ KT X L) :
    ∃ (a b : X.K) (κ : Ω) (S : Finset Ω) (φ : HahnSeries ℚ Ω), κ ≠ 0 ∧ a ∈ KT X L ∧ b ∈ KT X L ∧
      f * b = algebraMap Ω X.K κ * a ∧ Prim A (X.exp a) ∧ Prim A (X.exp b) ∧
      (∀ r, (X.exp a).coeff r ∈ IntermediateField.adjoin ℚ (S : Set Ω) ∧
        (X.exp b).coeff r ∈ IntermediateField.adjoin ℚ (S : Set Ω)) ∧
      (∀ r, φ.coeff r ∈ A) ∧ Sp L φ ∧
      ∀ r, CgA A l n ((φ * X.exp a * X.exp b).coeff r) ((theta L (X.exp a) * X.exp b - X.exp a * theta L (X.exp b)).coeff r) := by
  obtain ⟨a, b, κ, S, hκ, hfb, ha, hb, hbinv, hS⟩ := GlobalTheory.exists_prim_frac_level_one ε X hj l A hl f hf
  have hbK : b ∈ KT X L := (RingHom.mem_eqLocusField).2 (hbinv _)
  have hcK : algebraMap Ω X.K κ ∈ KT X L := (RingHom.mem_eqLocusField).2 ((X.sl _).commutes κ)
  have haK : a ∈ KT X L := by
    have e : a = (algebraMap Ω X.K κ)⁻¹ * (f * b) := by
      rw [hfb, ← mul_assoc, inv_mul_cancel₀ ((map_ne_zero _).2 hκ), one_mul]
    rw [e]; exact (KT X L).mul_mem ((KT X L).inv_mem hcK) ((KT X L).mul_mem hfK hbK)
  have hsa : Sp L (X.exp a) := (KTExp.mem_KT_iff ε X L hL a).1 haK
  have hsb : Sp L (X.exp b) := (KTExp.mem_KT_iff ε X L hL b).1 hbK
  have hP : Prim A (X.exp a * X.exp b) := Prim.mul A _ _ ha hb
  obtain ⟨Q, hQA, hQs, hQP⟩ := GlobalTheory.prim_inv_mod_pow l A hl n L (X.exp a * X.exp b) hL hP (sp_mul hsa hsb)
  have hDA : ∀ r, (theta (L:ℚ) (X.exp a) * X.exp b - X.exp a * theta (L:ℚ) (X.exp b)).coeff r ∈ A :=
    intA_sub A (intA_mul A (intA_theta A ha.1 hsa) hb.1) (intA_mul A ha.1 (intA_theta A hb.1 hsb))
  have hDs : Sp L (theta (L:ℚ) (X.exp a) * X.exp b - X.exp a * theta (L:ℚ) (X.exp b)) :=
    sp_sub (sp_mul (sp_theta _ hsa) hsb) (sp_mul hsa (sp_theta _ hsb))
  refine ⟨a, b, κ, S, Q * (theta (L:ℚ) (X.exp a) * X.exp b - X.exp a * theta (L:ℚ) (X.exp b)),
    hκ, haK, hbK, hfb, ha, hb, hS, intA_mul A hQA hDA, sp_mul hQs hDs, ?_⟩
  intro r
  generalize theta (L:ℚ) (X.exp a) * X.exp b - X.exp a * theta (L:ℚ) (X.exp b) = D at hDA ⊢
  choose z hzA hz using hQP
  have e : (Q * D * X.exp a * X.exp b).coeff r - D.coeff r = (D * (Q * (X.exp a * X.exp b) - 1)).coeff r := by
    rw [show Q * D * X.exp a * X.exp b = D * (Q * (X.exp a * X.exp b)) by ring, mul_sub, mul_one,
      HahnSeries.coeff_sub]
  refine ⟨∑ ij ∈ Finset.addAntidiagonal D.isPWO_support (Q * (X.exp a * X.exp b) - 1).isPWO_support r,
    D.coeff ij.1 * z ij.2, Subring.sum_mem A.toSubring (fun ij _ => mul_mem (hDA _) (hzA _)), ?_⟩
  rw [e, HahnSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ij _ => ?_)
  rw [HahnSeries.coeff_sub, hz ij.2]; ring
end GlobalTheory.PairTop
