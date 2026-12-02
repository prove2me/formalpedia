-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_mem_span_of_forall_toLocal_mem_80940ed8efbf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:31:09.773346+00:00
-- url     : https://prove2.me/submissions/6b04f5fa-41c3-4409-b17e-7324240d89f6

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Theorems.hex_a8.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_repr_toLocal_0c2e14088b4d
import Theorems.hex_45.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_localLattice_le_intCoords_19b49fa1eabd
import Theorems.hex_12.hex_c4.Thm_GroundTheory_Global_exists_eq_of_forall_mem_adicCompletionIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
open NumberField TensorProduct IsDedekindDomain Submodule
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
set_option linter.unusedSectionVars false
namespace GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
theorem _root_.solution {ι : Type*} (e : Module.Basis ι K V) {x : V}
    (hx : ∀ v, toLocal v x ∈ localLattice v (span (𝓞 K) (Set.range e))) :
    x ∈ span (𝓞 K) (Set.range e) := by
  rw [e.mem_span_iff_repr_mem (𝓞 K)]
  intro i
  obtain ⟨z, hz⟩ := GroundTheory.Global.exists_eq_of_forall_mem_adicCompletionIntegers K (e.repr x i)
    fun v => by
      have h := localLattice_le_intCoords v e (hx v) i
      rw [repr_toLocal] at h
      exact h
  exact ⟨z, hz⟩
end GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
