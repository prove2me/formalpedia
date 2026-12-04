-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.exponent_sum_zero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:59:54.277927+00:00
-- url     : https://prove2.me/submissions/cefd1097-373a-4ab5-b655-024531a45535

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_71.hex_91.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_lattice_incl_iff_ring
import Theorems.hex_5c.hex_5d.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_deltaIn_map_holds
import Theorems.hex_0d.hex_f9.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_pow_sum_smul_mem_delta_tensor
import Theorems.hex_19.hex_e4.Thm_Formalism_CohomologicalDescent_RealLocalDeltaNabla_real_exponent_bound
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution : ESumZero := by
  intro hAZ O _ _ _ _ l hl hlO ι _ r n hn ν hν h0
  have h0' := h0
  unfold eSum at h0'
  have hz := fun i => (Finset.sum_eq_zero_iff.mp h0') i (Finset.mem_univ i)
  have hinc := fun i => hAZ (r i) (n i) (hn i) (ν i) (hν i) l hl
  have hinc0 : ∀ i, InclZ (r i) (n i) (hn i) (ν i) l 0 := fun i => (hz i) ▸ hinc i
  have hdw : ∀ i, dualWeyl O (r i) (n i) (ν i) = weyl O (r i) (n i) (hn i) (ν i) := by
    intro i
    apply le_antisymm
    · intro x hx
      have hx' := (lattice_incl_iff_ring O l hl hlO (r i) (n i) (hn i) (ν i) 0).1 (hinc0 i) x hx
      simpa using hx'
    · rw [← deltaIn_map_holds O (r i) (n i) (hn i) (ν i) (hν i)]
      exact Submodule.map_subtype_le _ _
  have htop : Delta O r n hn ν = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy := pow_sum_smul_mem_delta_tensor O l hl hlO ι r n hn ν (fun _ => 0) hinc0 y
    simpa using hy
  refine ⟨hdw, htop, fun G _ Γ K ρK => ?_⟩
  have hA := real_exponent_bound hAZ O l hl hlO ι r n hn ν hν G Γ K ρK
  rw [h0] at hA
  refine ⟨le_antisymm ?_ ?_, Nat.le_zero.mp hA.2⟩
  · intro f hf
    unfold formsIn at hf
    exact hf.1
  · intro f hf
    simpa using hA.1 f hf
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
