-- Prove2me | solution 1 for GlobalTheory.LagVac.finite_quot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:16:08.539519+00:00
-- url     : https://prove2.me/submissions/2222b167-9b3f-4c6e-b752-1d64936a2830

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
import Theorems.hex_d3.hex_6a.Thm_GlobalTheory_exists_finite_integer_residues

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.LagVac
open GlobalTheory.WeilM GlobalTheory.VacLoc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {κ : Type} [Fintype κ]
variable [Invertible (2 : k)] (ψ : AddChar k ℂ)
open GlobalTheory.IrredSB
omit [Invertible (2 : k)]
theorem solution [CharZero k] (Y Y' : Type) [Fintype Y] [Fintype Y'] {N : ℕ} (hN : 0 < N) :
    Finite ((intMat k Y Y' × intMat k Y Y') ⧸
      (nsmulAddMonoidHom N : intMat k Y Y' × intMat k Y Y' →+ intMat k Y Y' × intMat k Y Y').range) := by
  obtain ⟨ι, hι, x, hx, h⟩ := GlobalTheory.exists_finite_integer_residues k N hN
  let g : (Y → Y' → ι) → intMat k Y Y' := fun f => ⟨Matrix.of fun r q => x (f r q), fun r q => hx _⟩
  have hg : ∀ t : intMat k Y Y', ∃ f u, t = g f + N • u := by
    intro t
    choose f u hu hf using fun r q => h (t.1 r q) (t.2 r q)
    refine ⟨f, ⟨Matrix.of u, hu⟩, Subtype.ext ?_⟩
    ext r q
    simpa [g] using hf r q
  refine Finite.of_surjective (fun f : (Y → Y' → ι) × (Y → Y' → ι) => QuotientAddGroup.mk (g f.1, g f.2)) fun q => ?_
  induction q using QuotientAddGroup.induction_on with | H a => ?_
  obtain ⟨f, u, h1⟩ := hg a.1
  obtain ⟨f', u', h2⟩ := hg a.2
  refine ⟨(f, f'), QuotientAddGroup.eq.mpr ⟨(u, u'), ?_⟩⟩
  ext1
  · simp [h1]
  · simp [h2]
