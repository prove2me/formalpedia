-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.integral_eq_formalDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:38.505974+00:00
-- url     : https://prove2.me/submissions/8c13d4f5-38ac-423a-b679-dc155ccfcc3b

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_4b.hex_cf.Thm_GroundTheory_Automorphic_SchurOrthogonality_schur_orthogonality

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
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπ : IsAdmissible π) [π.IsIrreducible]
    (hπ2 : IsSquareIntegrable Z ν π) (v : V) (φ : smoothVectors (Representation.dual π)) (w : V)
    (ψ : smoothVectors (Representation.dual π)) :
    ∫ q : G ⧸ Z, (φ : Module.Dual ℂ V) (π q.out v) * (ψ : Module.Dual ℂ V) (π q.out⁻¹ w) ∂ν =
      (formalDegree ν π : ℂ)⁻¹ * ((φ : Module.Dual ℂ V) w * (ψ : Module.Dual ℂ V) v) := by
  have h := schur_orthogonality hπ hπ2
  rw [formalDegree, dif_pos h]
  exact h.choose_spec.2 v φ w ψ
end GroundTheory.Automorphic.SchurOrthogonality
