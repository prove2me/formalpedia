-- Prove2me | solution 1 for PositivityTheory.KB.TwAG.aGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:03:01.014072+00:00
-- url     : https://prove2.me/submissions/b92b3a96-eca6-402e-a09d-3723700f75e1

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_ContDiffAtComp
import Definitions.hex_74.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SmoothCompositionIdentity_MatOne
import Theorems.hex_59.hex_98.Thm_PositivityTheory_KB_TwAG_at_one
import Theorems.hex_5a.hex_d0.Thm_PositivityTheory_KB_BlockInvariants_simplex_mem
import Theorems.hex_8b.hex_36.Thm_PositivityTheory_KB_BlockInvariants_trans_pos
import Theorems.hex_61.hex_12.Thm_PositivityTheory_KB_TwAG_transport
import Theorems.hex_11.hex_c1.Thm_PositivityTheory_KB_WhittakerCocycle_pos_open_convex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL Topology Filter
open scoped ContDiff
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwAG
open BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.TwAG
theorem _root_.solution : BlockInvariants.AGood := by
  intro hS L _ _ N q o ho
  have hop := (PositivityTheory.KB.WhittakerCocycle.pos_open_convex L N).1
  have key : ∀ h ∈ Pos L N, ContDiffAt ℝ ∞ o h ∧ extDeriv o h = 0 := fun h hh => by
    obtain ⟨g, hg⟩ := trans_pos hh
    have h1 := at_one o ho
    rw [← hg] at h1
    exact transport (actL g) o h1.1 h1.2 (Filter.eventually_of_mem (hop.mem_nhds hh) fun x hx => ho g x hx)
  refine ⟨fun h hh => (key h hh).1.continuousAt.continuousWithinAt, funext fun y => ?_⟩
  have h2 := hS (HS L N) (Pos L N) hop (PositivityTheory.KB.WhittakerCocycle.pos_open_convex L N).2 q o
    (fun h hh => ((key h hh).1.of_le (by simp)).contDiffWithinAt) (fun j => (y j).1) fun j => (y j).2
  refine Eq.trans h2 ?_
  unfold intS
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  rw [(key _ (simplex_mem (fun j => (y j).2) ht)).2]
  rfl
end PositivityTheory.KB.TwAG
