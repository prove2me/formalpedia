-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.continuous_sigR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:43:02.393872+00:00
-- url     : https://prove2.me/submissions/2025990e-e19b-4908-8515-f3a107822e56

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_62.hex_24.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_sigR_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
theorem _root_.solution (σ : E →ₐ[F] E) : Continuous (sigR (Fv F v) σ) := by
  let f : (Fv F v ⊗[F] E) →ₗ[Fv F v] (Fv F v ⊗[F] E) :=
    { toFun := sigR (Fv F v) σ, map_add' := map_add _, map_smul' := fun t x => sigR_smul σ t x }
  exact IsModuleTopology.continuous_of_linearMap f
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
