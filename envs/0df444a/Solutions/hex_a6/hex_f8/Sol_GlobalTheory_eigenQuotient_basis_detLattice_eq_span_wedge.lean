-- Prove2me | solution 1 for GlobalTheory.eigenQuotient_basis_detLattice_eq_span_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:13:43.560957+00:00
-- url     : https://prove2.me/submissions/6004b42c-9b9d-470e-9a1f-29d75d3f793c

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_24.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerBasisLatticePrincipalStatement
import Definitions.hex_ce.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisOfLatticeSpanStatement
import Definitions.hex_99.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLatticeStatement
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLatticeStatement
import Definitions.hex_06.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigen
import Theorems.hex_34.hex_fc.Thm_GlobalTheory_T_eigen_projection_quotient_lattice
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_T_exists_basis_of_lattice_span
import Theorems.hex_d6.hex_21.Thm_GlobalTheory_T_exists_spanning_image_lattice
import Theorems.hex_d9.hex_6e.Thm_GlobalTheory_T_exteriorPower_basis_lattice_principal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h N : ℕ), v.Integers O → ∀ (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → Module.finrank C (eig C ρ τ) = N → ∃ b : Module.Basis (Fin N) C (eig C ρ τ), quotLattice C ρ τ = (Submodule.span O (Set.range b) : Set (eig C ρ τ)) ∧ Module.finrank C (detLine C ρ τ N) = 1 ∧ exteriorPower.ιMulti C N b ≠ 0 ∧ detLattice C ρ τ N = Submodule.span O {exteriorPower.ιMulti C N b} := by
  intro C _ v O _ _ Λ _ h N hv ρ τ hind hsup hrank
  obtain ⟨π, hπ1, -, hq⟩ := GlobalTheory.T.eigen_projection_quotient_lattice C O Λ h ρ τ hind hsup
  have hsurj : Function.Surjective π := fun x => ⟨(x : Fin h → C), hπ1 x⟩
  obtain ⟨g, hgC, hgO⟩ := GlobalTheory.T.exists_spanning_image_lattice C O (eig C ρ τ) h π hsurj
  obtain ⟨b, hb⟩ := GlobalTheory.T.exists_basis_of_lattice_span C v O (eig C ρ τ) h N g hv hgC hrank
  have hQ : quotLattice C ρ τ = (Submodule.span O (Set.range b) : Set (eig C ρ τ)) := by
    rw [hq, hgO, hb]
  obtain ⟨h1, h2, h3⟩ := GlobalTheory.T.exteriorPower_basis_lattice_principal C O (eig C ρ τ) N b
  refine ⟨b, hQ, h1, h2, ?_⟩
  unfold detLattice
  rw [hQ]
  exact h3
end GlobalTheory
