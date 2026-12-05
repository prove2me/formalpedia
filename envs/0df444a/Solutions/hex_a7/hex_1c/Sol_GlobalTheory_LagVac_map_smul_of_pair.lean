-- Prove2me | solution 1 for GlobalTheory.LagVac.map_smul_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:56:22.116947+00:00
-- url     : https://prove2.me/submissions/c99fa188-2a5b-4cd6-b578-73c48026dbdf

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
import Theorems.hex_41.hex_c7.Thm_GlobalTheory_LagVac_eq_zero_of_symp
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
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
theorem solution {M : Type} [AddCommGroup M] [Module k M] (wT wM : M →+ (κ → k) × (κ → k)) (p : M → M → k)
    (hp : ∀ (c : k) Y z, p (c • Y) z = c * p Y z)
    (hT : ∀ Y Y', (wT Y).1 ⬝ᵥ (wT Y').2 - (wT Y').1 ⬝ᵥ (wT Y).2 = 0)
    (hTM : ∀ Y z, (wT Y).1 ⬝ᵥ (wM z).2 - (wM z).1 ⬝ᵥ (wT Y).2 = p Y z)
    (hsp : ∀ w, ∃ Y z, wT Y + wM z = w) (c : k) (Y : M) : wT (c • Y) = c • wT Y := by
  refine sub_eq_zero.mp (eq_zero_of_symp _ fun w => ?_)
  obtain ⟨Y', z, rfl⟩ := hsp w
  have h1 := hT (c • Y) Y'
  have h2 := hT Y Y'
  have h3 := hTM (c • Y) z
  have h4 := hTM Y z
  rw [hp] at h3
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  linear_combination h1 - c * h2 + h3 - c * h4
