-- Prove2me | solution 1 for PositivityTheory.PfBern.Unit.formSchurGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:08:20.005869+00:00
-- url     : https://prove2.me/submissions/83395be8-5638-46bf-b6db-6529faca9236

import Mathlib
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_cf.hex_95.Def_GroundTheory_AutomorphicForms_LocallyConstantCompact
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_ed.hex_39.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_UnitaryKirillovModel_KirillovEndUnitaryOfTheoremA
import Theorems.hex_b5.hex_0a.Thm_PositivityTheory_PfBern_Unit_invFormScalar_of_admissible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Unit
namespace PositivityTheory.PfBern.Unit
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : FormSchurGL k := by
  intro n V _ _ π B₀ hadm hirr _ h2 h3
  exact invFormScalar_of_admissible π hadm B₀ h2 h3
end PositivityTheory.PfBern.Unit
