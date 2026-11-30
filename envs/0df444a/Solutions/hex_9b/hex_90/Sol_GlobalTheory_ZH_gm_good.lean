-- Prove2me | solution 1 for GlobalTheory.ZH.gm_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:29:09.199131+00:00
-- url     : https://prove2.me/submissions/d58d4751-d676-4f54-b927-b3e497829550

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Theorems.hex_0a.hex_49.Thm_GlobalTheory_ZH_torus_good
import Theorems.hex_e8.hex_68.Thm_GlobalTheory_ZH_squareForm_tendsto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
namespace GlobalTheory.ZH
theorem _root_.solution (k : Type) [Field k] (r : ℕ) :
    (torusFib k ℤ).Good (2 * r + 1) squareForm (J := Finset.Icc (-(r : ℤ)) r) Subtype.val
      fun i => torusSec k ℤ 1 (AddMonoidAlgebra.single i.1 1) := by
  refine torus_good k ℤ _ squareForm squareForm_tendsto _ (fun α => ?_) fun i j m h => Subtype.ext ?_
  · rw [short_squareForm_iff]
    simp
  · obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 i.2
    obtain ⟨h₃, h₄⟩ := Finset.mem_Icc.1 j.2
    simp only [nsmul_eq_mul] at h
    push_cast at h
    have hr : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have : m = 0 := by
      rcases lt_trichotomy m 0 with h' | h' | h'
      · nlinarith
      · exact h'
      · nlinarith
    simpa [this] using h
end GlobalTheory.ZH
