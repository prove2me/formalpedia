-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.mem_smoothVectors_dual_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:34:21.396557+00:00
-- url     : https://prove2.me/submissions/c2db0785-c817-4059-99ac-f939d08115d2

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Theorems.hex_c0.hex_f6.Thm_GroundTheory_Automorphic_SchurOrthogonality_rep_inv_apply_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate Module
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [FiniteDimensional ℂ V] (hπs : IsSmooth π)
    (φ : Module.Dual ℂ V) : φ ∈ smoothVectors (Representation.dual π) := by
  let b := Module.finBasis ℂ V
  have hopen : IsOpen ((⨅ i, stabilizerOf π (b i) : Subgroup G) : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => hπs (b i)
  refine Subgroup.isOpen_mono (fun h hh => ?_) hopen
  rw [mem_stabilizerOf]
  have hh' : ∀ i, π h⁻¹ (b i) = b i := by
    intro i
    have : π h (b i) = b i := mem_stabilizerOf.1 (Subgroup.mem_iInf.1 hh i)
    conv_lhs => rw [← this]
    exact rep_inv_apply_apply π h (b i)
  have hid : π h⁻¹ = LinearMap.id := b.ext fun i => by rw [hh', LinearMap.id_apply]
  ext x
  rw [dual_apply_apply, hid, LinearMap.id_apply]
end GroundTheory.Automorphic.SchurOrthogonality
