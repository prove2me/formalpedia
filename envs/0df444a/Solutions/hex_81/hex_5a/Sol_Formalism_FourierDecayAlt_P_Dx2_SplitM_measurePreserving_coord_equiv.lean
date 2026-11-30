-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SplitM.measurePreserving_coord_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:21:27.604178+00:00
-- url     : https://prove2.me/submissions/b08294b1-97ce-43e1-b6f0-7ade3f3606ef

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
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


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
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SplitM
open Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.SplitM
theorem _root_.solution : MeasurePreserving (e1 (k := k) (j := j) (ρ := ρ)) volume volume := by

  have g1 : MeasurePreserving (fun (c : Fin (2 * (j + ρ) + k + 1) → Fin 1 → ℂ) (i : Fin (2 * (j + ρ) + k + 1)) => c i 0)
      volume volume :=
    measurePreserving_pi (fun _ => (volume : Measure (Fin 1 → ℂ))) (fun _ => (volume : Measure ℂ))
      (f := fun _ => MeasurableEquiv.funUnique (Fin 1) ℂ) (fun _ => measurePreserving_funUnique volume (Fin 1))
  set σ : U.Ix k j ρ ≃ Fin (2 * (j + ρ) + k + 1) := swapIx.trans (U.eB k j ρ)
  have g2 := (measurePreserving_piCongrLeft (fun _ : Fin (2 * (j + ρ) + k + 1) => (volume : Measure ℂ)) σ).symm
  have g3a := measurePreserving_sumPiEquivProdPi (X := fun _ : (Fin j ⊕ Fin (2 * ρ + k + 1)) ⊕ Fin j => ℂ)
    (fun _ => (volume : Measure ℂ))
  have g3b := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin j ⊕ Fin (2 * ρ + k + 1) => ℂ)
    (fun _ => (volume : Measure ℂ))
  have g3 := (g3b.prod (MeasurePreserving.id (volume : Measure (Fin j → ℂ)))).comp g3a
  have ga := g3.comp (g2.comp g1)

  have hP : IsProbabilityMeasure (volume : Measure (G.UT 1 → ℂ)) := by
    rw [MeasureTheory.volume_pi, Measure.pi_of_empty]; infer_instance
  have gb : MeasurePreserving (fun (q : (G.UT 1 → ℂ) × (Fin 1 → ℝ)) => q.2 0) volume volume := by
    have a := (measurePreserving_funUnique (volume : Measure ℝ) (Fin 1))
    have b : MeasurePreserving (Prod.snd : (G.UT 1 → ℂ) × (Fin 1 → ℝ) → (Fin 1 → ℝ)) volume volume :=
      measurePreserving_snd
    exact a.comp b
  have h := ga.prod gb
  have heq : (e1 (k := k) (j := j) (ρ := ρ)) = Prod.map
      ((Prod.map (⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin j ⊕ Fin (2 * ρ + k + 1) => ℂ)) id ∘
        ⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : (Fin j ⊕ Fin (2 * ρ + k + 1)) ⊕ Fin j => ℂ)) ∘
        ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (2 * (j + ρ) + k + 1) => ℂ) σ).symm ∘
          fun (c : Fin (2 * (j + ρ) + k + 1) → Fin 1 → ℂ) i => c i 0)
      (fun q : (G.UT 1 → ℂ) × (Fin 1 → ℝ) => q.2 0) := by
    funext x1
    rfl
  rw [heq]; exact h
end Formalism.FourierDecayAlt.P.Dx2.SplitM
