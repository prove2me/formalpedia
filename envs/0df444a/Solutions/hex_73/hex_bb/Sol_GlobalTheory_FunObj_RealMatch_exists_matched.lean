-- Prove2me | solution 1 for GlobalTheory.FunObj.RealMatch.exists_matched
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:49:50.245488+00:00
-- url     : https://prove2.me/submissions/c9753ece-d7e5-4aa4-ab2f-0ff0146956a9

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepresentationVacuumCosetVectorsGrid
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Theorems.hex_4e.hex_91.Thm_GlobalTheory_FunObj_toTens_surjective
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.FunObj
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
open GlobalTheory.FunObj.RealMatch
variable {W : G.Weil} (ρ : RealMatch W)
namespace GlobalTheory.FunObj.RealMatch
theorem _root_.solution (i j : ℕ) (b : (Unit × PolF D (G.V (.grid i (j + 1))).rank (G.V (.grid i j)).rank) ×
    PolF D (G.V (.grid i j)).rank (G.V (.grid (i + 1) j)).rank →₀ ℂ) :
    ∃ a : (Unit × PolF D (G.V (.grid i (j + 1))).rank (G.V (.grid (i + 1) (j + 1))).rank) ×
      PolF D (G.V (.grid (i + 1) (j + 1))).rank (G.V (.grid (i + 1) j)).rank →₀ ℂ, ∀ t : T, ρ.Matched (t := t) (i := i) (j := j) a b := by
  obtain ⟨x, hx⟩ := ρ.onto_small i j (toTens b)
  obtain ⟨a, rfl⟩ := toTens_surjective x
  exact ⟨a, fun _ => hx⟩
end GlobalTheory.FunObj.RealMatch
