-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.herm_integrand_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:29.071132+00:00
-- url     : https://prove2.me/submissions/b4b10b1e-fdb6-483f-a313-f6d6240b1b7a

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπ2 : IsSquareIntegrable Z ν π) (φ₀ : Module.Dual ℂ V)
    (v w : V) : ∀ g, ∀ z ∈ Z, φ₀ (π (g * z) v) * conj (φ₀ (π (g * z) w)) =
      φ₀ (π g v) * conj (φ₀ (π g w)) := by
  intro g z hz
  obtain ⟨c, hc1, hc⟩ := hπ2.1 z hz
  simp only [map_mul, Module.End.mul_apply, hc, map_smul, smul_eq_mul]
  calc c * φ₀ (π g v) * (conj c * conj (φ₀ (π g w)))
      = (c * conj c) * (φ₀ (π g v) * conj (φ₀ (π g w))) := by ring
    _ = φ₀ (π g v) * conj (φ₀ (π g w)) := by
        rw [Complex.mul_conj', hc1]
        simp
end GroundTheory.Automorphic.SchurOrthogonality
