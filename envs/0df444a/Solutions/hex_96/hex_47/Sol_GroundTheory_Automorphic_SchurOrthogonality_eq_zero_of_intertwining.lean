-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.eq_zero_of_intertwining
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:14.70282+00:00
-- url     : https://prove2.me/submissions/c9c1615d-0e5a-4b79-babe-7084e17ed395

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_62.hex_ae.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_intertwiningMap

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
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπs : IsSmooth π) (hσ : IsAdmissible σ) [π.IsIrreducible]
    [σ.IsIrreducible] (hne : IsEmpty (π.Equiv σ))
    (T : V →ₗ[ℂ] Module.Dual ℂ (smoothVectors (Representation.dual σ)))
    (hT : ∀ h v ψ, T (π h v) ψ = T v (contragredient σ h⁻¹ ψ)) :
    ∀ v ψ, T v ψ = 0 := by
  obtain ⟨E, hE⟩ := exists_intertwiningMap hπs hσ T hT
  rcases Representation.IsIrreducible.bijective_or_eq_zero E with hb | h0
  · exact (hne.false (E.ofBijective hb)).elim
  · intro v ψ
    rw [hE, h0]
    exact map_zero _
end GroundTheory.Automorphic.SchurOrthogonality
