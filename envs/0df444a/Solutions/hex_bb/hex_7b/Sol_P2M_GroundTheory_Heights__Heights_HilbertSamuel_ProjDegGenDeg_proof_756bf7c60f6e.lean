-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjDegGenDeg_proof_756bf7c60f6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:11:20.696887+00:00
-- url     : https://prove2.me/submissions/b9e1c7f7-4dee-43df-9775-d3b4716df49b

import Mathlib
import Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_69.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenericFibre
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_7e.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ChooseLePowDivFactorial
import Definitions.hex_af.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjDegGenDeg
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjDegGenDeg_succ_rpow_isBigO_48b71127309c
import Theorems.hex_09.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjDegGenDeg_eq_zero_of_isBigO_74da99b45999
import Theorems.hex_ca.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenericFibre_proof_60b7ad25b3a7
import Theorems.hex_88.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsRank_proof_77976d85e27e
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150
import Theorems.hex_99.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_finrank_sec_asymp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
open ProjDegGenDeg
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ProjDegGenDeg
theorem _root_.solution (hR : RankOfSections.Statement) : ProjDegGenDeg.Statement := by
  intro D Ω _ _ κ _ x e hA hF
  obtain ⟨hq, hdim⟩ := GenericFibre.proof Ω κ x D hA
  obtain ⟨C, hC⟩ := hR κ _ D hq hdim
  set γ : ℤ := genDeg (ι := GlobalTheory κ) (coordIdeal ℤ x) D 1 with hγ
  have hγ' : GroundTheory.Heights₂.Heights.NumbersDVR.intNum ℚ
      ((coordIdeal ℤ x).map (MvPolynomial.map (Int.castRingHom ℚ)))
      (fun _ : Fin D => fun _ : Unit => (1 : ℤ)) = γ := by
    rw [hγ]; unfold genDeg; congr 1

  have h1 : (fun n : ℕ => (Module.finrank ℤ (sec ℤ x n) : ℝ) - (γ : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ))
      =O[atTop] fun n : ℕ => (n : ℝ) ^ D / (n : ℝ) := by
    refine IsBigO.trans ?_ (succ_rpow_isBigO D)
    refine IsBigO.of_bound C (Eventually.of_forall fun n => ?_)
    have hn := hC n
    rw [hγ', SectionsRank.proof Ω κ x n] at hn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast hn

  have h2 := finrank_sec_asymp x e hF
  have h3 : (fun n : ℕ => (((projDeg x e : ℝ) - (γ : ℝ)) / (D.factorial : ℝ)) * (n : ℝ) ^ D)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ D / (n : ℝ) :=
    (h1.sub h2).congr_left fun n => by ring
  have h4 := eq_zero_of_isBigO D _ h3
  have hfac : (D.factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_zero_iff, sub_eq_zero] at h4
  rcases h4 with h4 | h4
  · exact_mod_cast h4.symm
  · exact absurd h4 hfac
end ProjDegGenDeg
end GroundTheory.Heights₂.Heights.HilbertSamuel
