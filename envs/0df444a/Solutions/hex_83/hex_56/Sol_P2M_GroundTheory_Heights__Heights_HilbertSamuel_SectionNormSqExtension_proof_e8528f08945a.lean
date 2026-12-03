-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_proof_e8528f08945a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T02:41:19.542152+00:00
-- url     : https://prove2.me/submissions/5a812800-1535-401e-957d-474c2bc7c256

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
import Theorems.hex_1d.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_identity_bfc0bb058e39
import Theorems.hex_20.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_conj_012dcc8ae384
import Theorems.hex_22.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_pos_81f7cf726680
import Theorems.hex_8e.hex_61.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_smul_b12d06e8da6a
import Theorems.hex_8a.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_Sf_value_1c264484b9e3
import Theorems.hex_02.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffOn_Sf_53fc3488ec76
import Theorems.hex_d5.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_chartData_1b4f227bca6c
import Theorems.hex_ab.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_exists_gens_a66f578fcdf9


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open SectionNormSqExtension
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SectionNormSqExtension
theorem _root_.solution (h₁ : LeviLogFlat.Statement) (h₂ : LeviHolPerturb.Statement)
    (h₃ : LeviCompHol.Statement) (h₄ : LeviFSInvariant.Statement) : SectionNormSqExtension.Statement := by
  intro K _ _ ι _ Ω _ y A m N v hsm hconj hv hgen
  choose d e G he hG hGy using exists_chartData y A m N v hv
  obtain ⟨F, hF, hFspan⟩ := exists_gens y
  exact ⟨Sf d G A m F, contDiffOn_Sf hsm, fun x hx => Sf_pos hgen he hG hGy hFspan hx,
    fun c x hc => Sf_smul he hG (fun p hp => (hF p hp).1) hc x, fun x => Sf_conj hconj m d G F x,
    fun x hx => Sf_value hv he hG hGy hF hx,
    fun z hz w hw => levi_identity h₁ h₂ h₃ h₄ hsm hgen he hG hGy hF hFspan hz hw⟩
end SectionNormSqExtension
end GroundTheory.Heights₂.Heights.HilbertSamuel
