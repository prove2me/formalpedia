-- Prove2me | solution 1 for GlobalTheory.LocM.Tower.isFractionRing_ball
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:39:17.410691+00:00
-- url     : https://prove2.me/submissions/9871c7a3-051a-4160-8a0e-1c5f36b3e405

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_6f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartEmbeddingHoldsStatement
import Definitions.hex_e6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartRootsHoldsStatement
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniquePoint
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTowerHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.Ex GlobalTheory.FullPoint MonObj
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Tower
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H}
theorem solution (C : Type) [NormedField C] [IsUltrametricDist C] : IsFractionRing (intO C) C := by 
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have : (y : C) ≠ 0 := by
      intro h
      have : y = 0 := Subtype.ext h
      exact nonZeroDivisors.coe_ne_zero ⟨y, hy⟩ this
    exact IsUnit.mk0 _ this
  · intro z
    by_cases hz : ‖z‖ ≤ 1
    · refine ⟨(⟨z, hz⟩, 1), ?_⟩
      simp; rfl
    · push_neg at hz
      have hz0 : z ≠ 0 := by
        intro h; rw [h] at hz; simp at hz; linarith
      have hinv : ‖z⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
      have hne : (⟨z⁻¹, hinv⟩ : intO C) ∈ nonZeroDivisors (intO C) := by
        apply mem_nonZeroDivisors_of_ne_zero
        intro h
        have : z⁻¹ = 0 := congrArg Subtype.val h
        exact hz0 (inv_eq_zero.mp this)
      refine ⟨(1, ⟨⟨z⁻¹, hinv⟩, hne⟩), ?_⟩
      show z * ((z⁻¹ : C)) = ((1 : intO C) : C)
      simp [hz0]
  · intro x y h
    exact ⟨1, by simpa using congrArg (fun t => t) (Subtype.ext h) |>.symm ▸ rfl⟩
