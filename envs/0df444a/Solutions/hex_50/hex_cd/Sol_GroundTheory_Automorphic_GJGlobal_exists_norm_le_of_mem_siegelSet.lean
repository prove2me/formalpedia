-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_norm_le_of_mem_siegelSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:40.971678+00:00
-- url     : https://prove2.me/submissions/843b70a4-e041-497b-b080-021f1a9549d8

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_b4.hex_48.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_norm_le_height_pow_neg_siegel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {ψ : AdelicGLn.AdelicGL K n → ℂ}
    (hψ : ψ ∈ AutomorphicForm.cuspForms K n) {ω : Set (AdelicGLn.AdelicGL K n)} (hω : IsCompact ω)
    (hωB : ω ⊆ ((Reduction.adelicBorel : Subgroup (AdelicGLn.AdelicGL K n)) :
      Set (AdelicGLn.AdelicGL K n))) {t₀ : ℝ} (ht₀ : 0 < t₀) (N : ℕ) :
    ∃ C : ℝ, ∀ x ∈ Reduction.siegelSet n ω t₀, x ∈ Reduction.normOneGL K n →
      ‖ψ x‖ ≤ C * (AutomorphicForm.height x ^ N)⁻¹ := by
  obtain ⟨C, hC⟩ := CuspidalSpectrum.exists_norm_le_height_pow_neg_siegel hψ hω hωB ht₀ N
  refine ⟨C, fun x hx hx1 => ?_⟩
  obtain ⟨b, hb, a, ⟨r, hr, hcond, rfl⟩, k, hk, rfl⟩ := hx
  exact hC b hb r hr hcond k hk _ hx1 rfl
end GroundTheory.Automorphic.GJGlobal
