-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SL.xiE_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:35:41.368751+00:00
-- url     : https://prove2.me/submissions/769b9268-18d9-4d70-9b5a-62132a44783a

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_ae.hex_2f.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_assoc_mp
import Theorems.hex_1a.hex_ed.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_measurePreserving_prod_middle_swap
import Theorems.hex_5e.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_dropE_mp
import Theorems.hex_5a.hex_43.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_shearE_mp
import Theorems.hex_b5.hex_9c.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_lwSplit_mp
import Theorems.hex_aa.hex_dc.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_utSplit_mp
import Theorems.hex_c6.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_probT
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SL
variable {ph n : ℕ}
variable (σ : Equiv.Perm (Fin ph))
namespace Formalism.FourierDecayAlt.P.Dx2.SL
theorem _root_.solution : MeasurePreserving (xiE (n := n) σ) volume (volume.prod volume) := by
  have hT := probT (ph + (n + 1))
  have i1 : SigmaFinite (volume : Measure (Fin (n + 1) → Fin ph → ℂ)) := inferInstance
  have i2 : SigmaFinite (volume : Measure (Fin ph → Fin (n + 1) → ℂ)) := inferInstance
  have i3 : SigmaFinite (volume : Measure (U.LW σ → ℂ)) := inferInstance
  have i4 : SigmaFinite (volume : Measure (G.UT ph → ℂ)) := inferInstance
  have i5 : SigmaFinite (volume : Measure (G.UT (n + 1) → ℂ)) := inferInstance
  have h1 : MeasurePreserving (dropE ((Fin 0 → Fin (ph + (n + 1)) → ℂ) × (Fin (ph + (n + 1)) → Fin 0 → ℂ))
      ((U.LW (sigP (n := n) σ) → ℂ) × (G.UT (ph + (n + 1)) → ℂ))) volume (volume.prod volume) :=
    dropE_mp _ _ volume _
  have h2 := (lwSplit_mp (n := n) σ).prod (utSplit_mp (ph := ph) (n := n))
  have h3 := (assoc_mp ((volume : Measure (U.LW σ → ℂ)).prod (volume : Measure (Fin (n + 1) → Fin ph → ℂ)))
    ((volume : Measure (G.UT ph → ℂ)).prod (volume : Measure (Fin ph → Fin (n + 1) → ℂ)))
    (volume : Measure (G.UT (n + 1) → ℂ))).symm _
  have h4 := (measurePreserving_prod_middle_swap (volume : Measure (U.LW σ → ℂ)) (volume : Measure (Fin (n + 1) → Fin ph → ℂ))
    (volume : Measure (G.UT ph → ℂ)) (volume : Measure (Fin ph → Fin (n + 1) → ℂ))).prod
    (MeasurePreserving.id (volume : Measure (G.UT (n + 1) → ℂ)))
  have h5 := (shearE_mp (n := n) σ).prod (MeasurePreserving.id (volume : Measure (G.UT (n + 1) → ℂ)))
  have h6 := (Measure.measurePreserving_swap (μ := ((volume : Measure (U.LW σ → ℂ)).prod (volume : Measure (G.UT ph → ℂ))))
    (ν := ((volume : Measure (Fin (n + 1) → Fin ph → ℂ)).prod (volume : Measure (Fin ph → Fin (n + 1) → ℂ))))).prod
    (MeasurePreserving.id (volume : Measure (G.UT (n + 1) → ℂ)))
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
end Formalism.FourierDecayAlt.P.Dx2.SL
