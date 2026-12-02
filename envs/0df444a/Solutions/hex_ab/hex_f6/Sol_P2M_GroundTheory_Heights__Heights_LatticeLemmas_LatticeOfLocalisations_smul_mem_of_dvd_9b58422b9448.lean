-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_dvd_9b58422b9448
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T15:29:46.510495+00:00
-- url     : https://prove2.me/submissions/edaa951f-f917-413b-b802-6a2f4725368f

import Mathlib
import Definitions.hex_8c.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Statements
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_ad.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLatticeOfLocalisations
import Theorems.hex_dc.hex_63.Thm_P2M_GroundTheory_Heights__Heights_LatticeLemmas_LatticeOfLocalisations_smul_mem_of_mem_integers_cfbd580cb4ce
import Theorems.hex_cc.hex_37.Thm_P2M_GroundTheory_Heights__Theta_Ex1GL_algebraMap_integer_mem_8fdc63dc86fc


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
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
theorem _root_.solution
    (P : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V))
    {d D : 𝓞 K} (h : d ∣ D) {y : v.adicCompletion K ⊗[K] V}
    (hy : algebraMap K (v.adicCompletion K) (d : K) • y ∈ P) :
    algebraMap K (v.adicCompletion K) (D : K) • y ∈ P := by
  obtain ⟨k, rfl⟩ := h
  rw [show ((d * k : 𝓞 K) : K) = (k : K) * (d : K) by push_cast; ring, map_mul, mul_smul]
  exact smul_mem_of_mem_integers v P (Theta.Ex1GL.algebraMap_integer_mem v k) hy
end GroundTheory.Heights₂.Heights.LatticeLemmas.LatticeOfLocalisations
