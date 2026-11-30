-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.formalDegree_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:53:39.541238+00:00
-- url     : https://prove2.me/submissions/0426929a-5f88-4d23-a632-83c21d21d5e0

import Mathlib
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Definitions.hex_2e.hex_9e.Def_GroundTheory_AutomorphicForms_CompactModCentre
import Theorems.hex_95.hex_3d.Thm_GroundTheory_Automorphic_SchurOrthogonality_mem_smoothVectors_dual_of_finiteDimensional
import Theorems.hex_07.hex_e6.Thm_GroundTheory_Automorphic_SchurOrthogonality_finiteDimensional_of_compactSpace
import Theorems.hex_d9.hex_d4.Thm_GroundTheory_Automorphic_SchurOrthogonality_isAdmissible_of_finiteDimensional
import Theorems.hex_8a.hex_34.Thm_GroundTheory_Automorphic_SchurOrthogonality_isSquareIntegrable_of_compactSpace
import Theorems.hex_fc.hex_3f.Thm_GroundTheory_Automorphic_SchurOrthogonality_sum_pairing_basis
import Theorems.hex_92.hex_1d.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_dual_apply_eq_one
import Theorems.hex_7e.hex_05.Thm_GroundTheory_Automorphic_SchurOrthogonality_formalDegree_pos
import Theorems.hex_5a.hex_91.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_eq_formalDegree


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
variable [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {Z : Subgroup G} [Z.Normal]
variable [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] {ν : Measure (G ⧸ Z)}
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)} [ν.IsHaarMeasure] [ν.IsMulRightInvariant] [CompactSpace (G ⧸ Z)]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution (hπs : IsSmooth π) [π.IsIrreducible]
    (h1 : ∀ z ∈ Z, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ v, π z v = c • v) :
    formalDegree ν π = Module.finrank ℂ V / ν.real univ := by
  have hfd : FiniteDimensional ℂ V := finiteDimensional_of_compactSpace hπs fun z hz => by
    obtain ⟨c, -, hc⟩ := h1 z hz
    exact ⟨c, hc⟩
  have hπ : IsAdmissible π := isAdmissible_of_finiteDimensional hπs
  have hπ2 : IsSquareIntegrable Z ν π := isSquareIntegrable_of_compactSpace hπs h1
  obtain ⟨v₀, ψ₀, h₀⟩ := exists_dual_apply_eq_one hπs
  have hsum := sum_pairing_basis hπ2 hπs v₀ ψ₀
  set b := Module.finBasis ℂ V
  let c : Fin (Module.finrank ℂ V) → smoothVectors (Representation.dual π) := fun j =>
    ⟨b.coord j, mem_smoothVectors_dual_of_finiteDimensional hπs _⟩
  have hterm : ∀ j, pairing Z ν π π v₀ (b.coord j) (b j) ψ₀ = (formalDegree ν π : ℂ)⁻¹ := by
    intro j
    have : pairing Z ν π π v₀ (b.coord j) (b j) ψ₀ = _ :=
      integral_eq_formalDegree hπ hπ2 v₀ (c j) (b j) ψ₀
    rw [this, h₀]
    simp [c, Basis.coord_apply, Basis.repr_self]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h₀,
    mul_one] at hsum
  have hd := formalDegree_pos (ν := ν) hπ hπ2
  have hvol : 0 < ν.real univ := by
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos ν univ_nonempty).ne' (measure_ne_top ν univ)
  have hd' : (formalDegree ν π : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have key : (Module.finrank ℂ V : ℂ) = ν.real univ * formalDegree ν π := by
    rw [← hsum, mul_assoc, inv_mul_cancel₀ hd', mul_one]
  have key' : (Module.finrank ℂ V : ℝ) = ν.real univ * formalDegree ν π := by exact_mod_cast key
  rw [key', mul_div_cancel_left₀ _ hvol.ne']
end GroundTheory.Automorphic.SchurOrthogonality
