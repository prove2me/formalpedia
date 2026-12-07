-- Prove2me | solution 1 for GlobalTheory.FlagZ.WeightDrop.dim_closure_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:34.37739+00:00
-- url     : https://prove2.me/submissions/c856bcd6-94d5-4ab5-add9-edfb09e03491

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_6d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFlagSmoothArithmetic
import Definitions.hex_3e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellVarietyDimensionCounts
import Definitions.hex_36.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricPullDetDual
import Theorems.hex_a1.hex_0f.Thm_GlobalTheory_FlagZ_Count_card_cellVar
import Theorems.hex_a9.hex_c4.Thm_GlobalTheory_FlagZ_smooth_dim_isArithVar_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.HermLB
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WeightDrop
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.FlagZ.WeightDrop
theorem _root_.solution (x : ι × Fin (N + 1)) (h₀ : 0 < (x.2 : ℕ)) (h₁ : (x.2 : ℕ) < N) :
    topologicalKrullDim (closure ({forget x (genericPoint (Fl ι N))} : Set (FlOmit x))) < ((dimFl ι N + 1 : ℕ) : WithBot ℕ∞) := by
  refine (topologicalKrullDim_subspace_le _ _).trans_lt ?_
  rw [(smooth_dim_isArithVar_part ι {y // y ≠ x} N (fun y => y.1.1) (fun y => y.1.2)).2.1,
    (Count.card_cellVar ι N).2.2 x h₀ h₁]
  exact_mod_cast Nat.lt_succ_self _
end GlobalTheory.FlagZ.WeightDrop
