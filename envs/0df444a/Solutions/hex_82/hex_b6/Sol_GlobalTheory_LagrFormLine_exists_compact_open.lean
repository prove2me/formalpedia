-- Prove2me | solution 1 for GlobalTheory.LagrFormLine.exists_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:31:04.381309+00:00
-- url     : https://prove2.me/submissions/dd0287b2-8ee2-42f0-8319-6f64c515cbcc

import Mathlib
import Definitions.hex_48.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecMapApply
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagCoIsotropic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.LinPair
noncomputable section
open GlobalTheory GlobalTheory.LagrFormLine
open MeasureTheory ValuativeRel
namespace GlobalTheory.LagrFormLine
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (κ : Type) [Fintype κ] : ∃ U : Set (κ → k), IsOpen U ∧ IsCompact U ∧ 0 ∈ U := by
  have h1 : IsCompact (𝒪[k] : Set k) := isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace 𝒪[k]))
  have h2 : IsOpen (𝒪[k] : Set k) := by
    letI := IsTopologicalAddGroup.rightUniformSpace k
    haveI := isUniformAddGroup_of_addCommGroup (G := k)
    exact Valued.isOpen_integer k
  exact ⟨Set.pi Set.univ fun _ => (𝒪[k] : Set k), isOpen_set_pi Set.finite_univ fun _ _ => h2,
    isCompact_univ_pi fun _ => h1, fun _ _ => zero_mem _⟩
end GlobalTheory.LagrFormLine
