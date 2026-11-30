-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.continuous_kap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:47:04.19103+00:00
-- url     : https://prove2.me/submissions/a1516aa5-ba01-49a2-a90c-5ec330237488

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_53.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ContinuousEvI
import Theorems.hex_ed.hex_9b.Thm_Formalism_L2_SG_Pf_MeasInfW_kap_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution : Continuous (kap I) := by
  apply IsModuleTopology.continuous_of_ringHom (R := Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF I.F)
  have := IsModuleTopology.toContinuousSMul (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) (TI I)
  have : (kap I).comp (algebraMap (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.AF I.F) (TT I)) =
      (algebraMap (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) (TI I)).comp
        (RingHom.fst (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) (Formalism.MainNotions.S.Af I.F)) := by
    ext a
    show kap I (algebraMap _ _ a) = algebraMap _ (TI I) a.1
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.algebraMap_self, RingHom.id_apply, kap_tmul]
  rw [this]
  exact (continuous_algebraMap (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) (TI I)).comp continuous_fst
end Formalism.L2.SG.Pf.MeasInfW
