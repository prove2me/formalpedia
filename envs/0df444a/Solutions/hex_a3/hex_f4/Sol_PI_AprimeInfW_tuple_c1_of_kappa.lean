-- Prove2me | solution 1 for PI.AprimeInfW.tuple_c1_of_kappa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:26:48.338068+00:00
-- url     : https://prove2.me/submissions/6a1e1194-9991-4775-be27-2ed1eb7f1a90

import Mathlib
import Definitions.hex_ca.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_TupStdOfTwo
import Definitions.hex_31.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_RmulFactsHolds
import Definitions.hex_2e.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ProperOne
import Definitions.hex_81.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacCut
import Definitions.hex_8d.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PolarMapContDiffAtBase
import Theorems.hex_fe.hex_90.Thm_PI_AprimeInfW_contDiffAt_bilinear_comp_prod
import Theorems.hex_0c.hex_48.Thm_PI_AprimeInfW_rm_bil
import Theorems.hex_d9.hex_2b.Thm_PI_AprimeInfW_eM_ex
import Theorems.hex_f0.hex_f4.Thm_PI_AprimeInfW_psiC_eq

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
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hK : LieComplementChartContDiffAt) : PolarMapContDiffAtBase := by
  intro D X u' ψ hT μinf νinf fibInf hP Ω a hC hD η _ eH hadd hb c S ι _ L hc hL
  obtain ⟨μ', _, eM, heM⟩ := eM_ex X
  obtain ⟨B, hB⟩ := rm_bil X eM heM
  obtain ⟨hA, -⟩ := hD eH eM hadd heM
  obtain ⟨hk, -⟩ := hK X u' ψ hT μinf νinf fibInf hP hb c S L hc hL
  have e : PsiC X u' a (kap0 X hb c L) eH =
      fun z => B (eM (a (eH.symm z.2))) (KapOrb X u' (kap0 X hb c L) z.1) := by
    rw [psiC_eq X u' a (kap0 X hb c L) eH eM]
    funext z
    rw [hB]
  unfold PolarChartContDiffAt
  rw [e]
  exact (contDiffAt_bilinear_comp_prod B (fun t => eM (a (eH.symm t))) _ 0 (eH (TI X u' hT)) hA hk).1
end PI.AprimeInfW
