-- Prove2me | solution 1 for GlobalTheory.LocM.allSteps_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:33:12.013009+00:00
-- url     : https://prove2.me/submissions/c98fbbc4-3d6c-45da-a8c3-5e8b82c967f3

import Mathlib
import Definitions.hex_51.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsPrincipalMapDifferent
import Definitions.hex_be.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedFlagsIff
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField TopologicalSpace IsLocalRing
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.ShFam GlobalTheory.TotalFrame GlobalTheory.FlagPts Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
namespace GlobalTheory.LocM
theorem _root_.solution {B : Mdl Y i₀} : Function.Injective (allSteps : Lat B → Finset (Step Y i₀)) := fun L L' h => by
  have h₁ : (⟨B, L, Classical.arbitrary _, 0, Nat.zero_le _⟩ : Step Y i₀) ∈ allSteps L' :=
    h ▸ mem_allSteps.2 ⟨_, _, _, rfl⟩
  obtain ⟨σ, r, hr, e⟩ := mem_allSteps.1 h₁
  exact eq_of_heq (Step.mk.inj e).2.1
end GlobalTheory.LocM
