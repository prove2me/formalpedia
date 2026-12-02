-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.IK_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:44.57551+00:00
-- url     : https://prove2.me/submissions/94cbec32-c720-4a45-b884-a8d2084834fe

import Definitions.hex_8a.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_QuotientTorusMinimumBound
import Definitions.hex_54.hex_79.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofSpanCondition
import Definitions.hex_2a.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IKDiscrete
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) : ∃ (_ : DiscreteTopology (IK I)) (_ : IsZLattice ℝ (IK I)),
    Module.finrank ℤ (IK I) = Module.finrank ℝ (IR I) := by
  haveI := IK_discrete hI
  haveI : IsZLattice ℝ (IK I) := ⟨IK_span⟩
  exact ⟨inferInstance, inferInstance, ZLattice.rank ℝ (IK I)⟩
end ReciprocityTheory.ChartRestriction.G.I2.ZM
