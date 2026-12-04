-- Prove2me | solution 1 for PI.AprimeInfW.hermEuc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:51:44.116476+00:00
-- url     : https://prove2.me/submissions/b2bd34d8-e32b-4c61-9bdf-ac69de96d848

import Mathlib
import Definitions.hex_b0.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_TupCut
import Definitions.hex_2b.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_HermEuc
import Theorems.hex_e6.hex_b0.Thm_PI_AprimeInfW_euc_coords
import Theorems.hex_ea.hex_d5.Thm_PI_AprimeInfW_densNu_holds
import Theorems.hex_b0.hex_7b.Thm_PI_AprimeInfW_fd_of
import Theorems.hex_68.hex_3f.Thm_PI_AprimeInfW_hermCoord_add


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
theorem _root_.solution : HermEuc := by
  intro D X u' ψ hT μinf νinf fibInf hP
  haveI : FiniteDimensional X.B.I.F X.B.I.E := fd_of X
  haveI : BorelSpace (HermR (Ainf X.B.I.F) X.B.I.cm.sig (D.R.rS + 1 + D.R.rS)) := ⟨rfl⟩
  obtain ⟨eH, hadd, hmap⟩ := euc_coords νinf (hermCoord X) (hermCoord_add X) _ (densNu_holds X u' ψ hT μinf νinf fibInf hP)
  exact ⟨_, inferInstance, eH, _, hadd, hmap⟩
end PI.AprimeInfW
