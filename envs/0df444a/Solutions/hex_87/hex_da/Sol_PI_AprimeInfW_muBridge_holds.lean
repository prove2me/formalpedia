-- Prove2me | solution 1 for PI.AprimeInfW.muBridge_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:07:35.257528+00:00
-- url     : https://prove2.me/submissions/5a4e6af8-b079-4244-98a4-9bc016cd10d4

import Mathlib
import Definitions.hex_46.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MuBridgeA
import Definitions.hex_14.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamCut
import Definitions.hex_25.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MatNDHHolds
import Definitions.hex_8c.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MuBridgeB
import Theorems.hex_3f.hex_29.Thm_PI_AprimeInfW_MuB_bL_apply
import Theorems.hex_0a.hex_b4.Thm_PI_AprimeInfW_MuB_det_fK
import Theorems.hex_5e.hex_59.Thm_PI_AprimeInfW_MuB_sqrt_matI
import Theorems.hex_e9.hex_0d.Thm_PI_AprimeInfW_densMu_holds
import Theorems.hex_82.hex_98.Thm_PI_AprimeInfW_matNDH_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets
open Classical
theorem solution : MuBridge := by
  intro D X u' ψ hT μinf νinf fibInf hP
  have hd : (matI X).det ≠ 0 := matNDH_holds X u' ψ hT μinf νinf fibInf hP
  obtain ⟨hB0, hsq⟩ := MuB.sqrt_matI X hd
  have hfd : LinearMap.det (MuB.fK X) ≠ 0 := by rw [MuB.det_fK]; exact hB0
  have hfun : (fun Y => reimV (fun v => betaV X v Y)) = (MuB.U X).symm ∘ (MuB.fK X) ∘ (tupCoord X) := by
    funext Y
    simp [MuB.fK, MuB.bL_apply]
  have hUm : Measurable (MuB.U X).symm := (MuB.U X).symm.continuous.measurable
  have hfKm : Measurable (MuB.fK X) := (LinearMap.continuous_of_finiteDimensional (MuB.fK X)).measurable
  have htm : Measurable (tupCoord X) := (tupCoord X).continuous.measurable
  have e1 : μinf.map ((MuB.U X).symm ∘ (MuB.fK X) ∘ (tupCoord X)) =
      ((μinf.map (tupCoord X)).map (MuB.fK X)).map (MuB.U X).symm := by
    rw [Measure.map_map hUm hfKm, Measure.map_map (hUm.comp hfKm) htm]
    rfl
  rw [hfun, e1, densMu_holds X u' ψ hT μinf νinf fibInf hP, Measure.map_smul,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hfd, Measure.map_smul, Measure.map_smul,
    ((MuB.U X).symm.measurePreserving).map_eq, smul_smul, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hsq,
    MuB.det_fK]
  congr 2
  have ha : |(MuB.Bq X).det| ≠ 0 := abs_ne_zero.2 hB0
  rw [abs_inv]
  field_simp
