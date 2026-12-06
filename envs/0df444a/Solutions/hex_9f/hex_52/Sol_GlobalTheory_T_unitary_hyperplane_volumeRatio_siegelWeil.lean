-- Prove2me | solution 1 for GlobalTheory.T.unitary_hyperplane_volumeRatio_siegelWeil
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:54:53.597616+00:00
-- url     : https://prove2.me/submissions/8eb72dd1-558e-43ae-8747-f58a3950cb83

import Mathlib
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_c7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeilStatement
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_DensityProductClosed_eulerProductOfDensities
import Theorems.hex_62.hex_89.Thm_GlobalTheory_GaussMean_oneVectorCc_of_siegelWeil
import Theorems.hex_eb.hex_82.Thm_GlobalTheory_LatticeDensityClosed_selfDualLatticeDensity
import Theorems.hex_0e.hex_31.Thm_GlobalTheory_RealPlaceMeasuresProof_realPlaceMeasures
import Theorems.hex_58.hex_ac.Thm_GlobalTheory_T_siegel_one_vector_measurable_of_compactSupport
import Theorems.hex_ba.hex_a1.Thm_GlobalTheory_UnfoldingObj_unfolding
import Theorems.hex_0c.hex_b2.Thm_GlobalTheory_UnitPerp_unitVectorPerp
import Theorems.hex_f8.hex_d5.Thm_GlobalTheory_UnitVectorPerpCompare_unitVectorPerp_iff
import Theorems.hex_58.hex_84.Thm_GlobalTheory_VolIndepClosed_volIndep
import Theorems.hex_31.hex_f0.Thm_GlobalTheory_VolRatioUnfold_volumeRatio_of_unfolding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
namespace GlobalTheory.UnitPerpObj
theorem unitVectorPerp (D : Formalism.BasicNotions.D7) : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.UnitVectorPerp D :=
  (GlobalTheory.UnitVectorPerpCompare.unitVectorPerp_iff D).1 (GlobalTheory.UnitPerp.unitVectorPerp D)
end GlobalTheory.UnitPerpObj
end
section
namespace GlobalTheory.VolRatioFromSecondClause
theorem volumeRatio : (∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsHermND σ J → Formalism.MainNotions.StandardLattice.SW1b2 F E σ M J) → ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.RT.MassRatioUnderVolume D :=
  fun hSW D =>
    GlobalTheory.VolRatioUnfold.volumeRatio_of_unfolding GlobalTheory.LatticeDensityClosed.selfDualLatticeDensity
      GlobalTheory.RealPlaceMeasuresProof.realPlaceMeasures GlobalTheory.DensityProductClosed.eulerProductOfDensities
      GlobalTheory.VolIndepClosed.volIndep GlobalTheory.UnitPerpObj.unitVectorPerp GlobalTheory.UnfoldingObj.unfolding hSW D
end GlobalTheory.VolRatioFromSecondClause
end
section
namespace GlobalTheory.VolRatioFromSiegelWeil
theorem volumeRatio :
    HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.RT.MassRatioUnderVolume D :=
  fun hP =>
    GlobalTheory.VolRatioFromSecondClause.volumeRatio
      (GlobalTheory.T.siegel_one_vector_measurable_of_compactSupport (GlobalTheory.GaussMean.oneVectorCc_of_siegelWeil hP))
end GlobalTheory.VolRatioFromSiegelWeil
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
theorem solution : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.RT.MassRatioUnderVolume D := by
  first | exact @GlobalTheory.VolRatioFromSiegelWeil.volumeRatio | exact GlobalTheory.VolRatioFromSiegelWeil.volumeRatio | (intros; apply GlobalTheory.VolRatioFromSiegelWeil.volumeRatio <;> assumption)
