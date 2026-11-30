-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_bergman_nonneg_de13871a8573
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:27:58.285017+00:00
-- url     : https://prove2.me/submissions/c95b8991-1ca2-456b-9aba-7029415d39e0

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_69.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanIntegrable
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensIntegrable
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_98.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsBis
import Definitions.hex_72.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalBergmanBound
import Definitions.hex_14.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUniformBergmanBound
import Definitions.hex_05.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartBergmanBound
import Definitions.hex_fd.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartTaylorCover
import Definitions.hex_3a.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexTaylorTwo
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_46.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanIntegrable
import Definitions.hex_60.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensIntegrable
import Definitions.hex_d9.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_BergmanLerpSelf
import Theorems.hex_ea.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_CP_sectionL2NormSq_nonneg_96f0a73b0349
import Theorems.hex_69.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPairing_ptNormSq_nonneg_5acc8821e37f
import Theorems.hex_20.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptNormSq_nonneg_d0797495dc03
import Theorems.hex_a9.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_sectionL2NormSq_nonneg_bda227904033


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
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {D : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {A : FinHolAtlas D X} {L : HolLineBundle A} (W : Weight L) (dV : SmoothVolume A)
    (V : Submodule ℂ (Fin A.n → X → ℂ)) (n : ℕ) (x : X) : 0 ≤ bergman W dV V n x :=
  Real.iSup_nonneg fun _ => div_nonneg (ptNormSq_nonneg W n _ x) (sectionL2NormSq_nonneg W dV n _)
end GroundTheory.Heights₂.Heights.HilbertSamuel
