-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.lint_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:07:06.065662+00:00
-- url     : https://prove2.me/submissions/ceaafd4c-4853-4c72-b9b1-5dfa66bcdd5b

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_c2.hex_80.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentBlockMeasure
import Theorems.hex_6f.hex_0a.Thm_PositivityTheory_AdelicQuotientData_HermitianFormNormLemmas_meas_blkmul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
attribute [local instance] sc_GA
attribute [local instance] borel_GA
attribute [local instance] sf_adele
attribute [local instance] neg_adele
attribute [local instance] PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_sf PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_add PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas.vec_neg
attribute [local instance] sf_nuD
namespace PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
theorem _root_.solution (d : ℕ) (F : GA E k → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ h, F h ∂nuD E k (d + 1) = ∫⁻ x, ∫⁻ n, F (blkU x * n) ∂nuD E k d
      ∂vecMeasure E (UnipotentBlockColumnIndex k (k - (d + 1)) (k - (d + 1))) := by
  calc ∫⁻ h, F h ∂nuD E k (d + 1)
      = ∫⁻ h, F h ∂Measure.map (fun p : (UnipotentBlockColumnIndex k (k - (d + 1)) (k - (d + 1)) → Ad E) × GA E k =>
          blkU p.1 * p.2) ((vecMeasure E (UnipotentBlockColumnIndex k (k - (d + 1)) (k - (d + 1)))).prod (nuD E k d)) := by
        rw [nuD_succ]
    _ = ∫⁻ p, F (blkU p.1 * p.2) ∂(vecMeasure E (UnipotentBlockColumnIndex k (k - (d + 1)) (k - (d + 1)))).prod (nuD E k d) :=
        lintegral_map hF (meas_blkmul _)
    _ = _ := lintegral_prod (fun p : (UnipotentBlockColumnIndex k (k - (d + 1)) (k - (d + 1)) → Ad E) × GA E k =>
          F (blkU p.1 * p.2)) (hF.comp (meas_blkmul _)).aemeasurable
end PositivityTheory.AdelicQuotientData.HermitianFormNormLemmas
