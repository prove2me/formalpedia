-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreLiftIntNum_proof_of_segreNum_44881415a9f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:42:27.716261+00:00
-- url     : https://prove2.me/submissions/75eb8592-c8ab-4285-a239-11577b00047b

import Mathlib
import Definitions.hex_af.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailFurther
import Definitions.hex_ae.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideRest
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_b1.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreFibresNef
import Definitions.hex_e6.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreInclWeightedHomogeneousComponent
import Definitions.hex_ce.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftMapMap
import Definitions.hex_a5.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelGenericPoint
import Definitions.hex_25.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeSegreLift
import Theorems.hex_1d.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_genPt_block_ne_zero_7575d18af8c9
import Theorems.hex_ad.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNef_segreLift_eq_mIdealOver_4eb6b51d42d3
import Theorems.hex_a6.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelGenericPoint_mIdealOver_genPt_ddee46354dc6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiProjPrime intNum)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver)
noncomputable section
open SegreNef
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace SegreLiftIntNum
theorem _root_.solution (hN : SegreNum.Statement) : SegreLiftIntNum.Statement := by
  intro F _ K _ _ ι _ W hW β
  have := hW.isPrime
  have h := hN F K ι _ (ModelGenericPoint.genPt W) (genPt_block_ne_zero W hW) 1 ![β]
  have hfun : (fun j : Fin 1 => IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit) (![β] j)) = ![IndefiniteRowSideFullHecke.Kleiman2.pullDeg β] := by
    funext j
    fin_cases j
    rfl
  rw [hfun, ModelGenericPoint.mIdealOver_genPt W hW.multiHomog] at h
  rw [segreLift_eq_mIdealOver W hW]
  exact h
end SegreLiftIntNum
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
