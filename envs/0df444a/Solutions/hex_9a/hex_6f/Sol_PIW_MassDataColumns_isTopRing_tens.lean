-- Prove2me | solution 1 for PIW.MassDataColumns.isTopRing_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:38:09.354474+00:00
-- url     : https://prove2.me/submissions/5c3dcd10-7fd6-4ce8-8a18-bd91591db007

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_c1.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace PIW.MassDataColumns
theorem _root_.solution : IsTopologicalRing (Af F ⊗[F] E) := by
  haveI : IsModuleTopology (Af F) (Af F ⊗[F] E) := ⟨rfl⟩
  first
  | exact IsModuleTopology.topologicalRing (Af F) (Af F ⊗[F] E)
  | exact IsModuleTopology.isTopologicalRing (Af F) (Af F ⊗[F] E)
  | exact IsModuleTopology.Module.isTopologicalRing (Af F) (Af F ⊗[F] E)
  | exact ModuleTopology.topologicalRing (Af F) (Af F ⊗[F] E)
end PIW.MassDataColumns
