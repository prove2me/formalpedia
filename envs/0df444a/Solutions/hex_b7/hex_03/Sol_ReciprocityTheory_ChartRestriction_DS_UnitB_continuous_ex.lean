-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitB.continuous_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:25:26.099549+00:00
-- url     : https://prove2.me/submissions/b627f24b-4262-4525-9af7-284b6692a3ce

import Definitions.hex_5b.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeB
import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Theorems.hex_15.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_hasDerivAt_expm
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace ReciprocityTheory.ChartRestriction.DS.UnitB
theorem _root_.solution {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) : Continuous (ex X hX) := by
  have h1 : Continuous (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X)) :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_expm X s).continuousAt
  unfold ex toG
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨h1, ?_⟩) _
  show Continuous fun s : ℝ => Formalism.REAL.Jm ε * (NormedSpace.exp ((s : ℂ) • X))ᴴ * Formalism.REAL.Jm ε
  exact (continuous_const.mul h1.matrix_conjTranspose).mul continuous_const
end ReciprocityTheory.ChartRestriction.DS.UnitB
