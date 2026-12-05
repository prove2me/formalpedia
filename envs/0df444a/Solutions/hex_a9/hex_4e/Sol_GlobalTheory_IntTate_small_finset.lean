-- Prove2me | solution 1 for GlobalTheory.IntTate.small_finset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:21:32.278846+00:00
-- url     : https://prove2.me/submissions/9b2838e0-f2ad-475b-b0a1-7864fe3cbabb

import Mathlib
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_d7.hex_81.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_Inertia
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_28.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSubOnePowTotient
import Definitions.hex_ae.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralTateInertiaCyclotomicTwistTorsion
import Theorems.hex_c6.hex_a5.Thm_GlobalTheory_IntTate_small_inf
import Theorems.hex_36.hex_2c.Thm_GlobalTheory_IntTate_small_top
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.KZ GlobalTheory.Glue
noncomputable section
open GlobalTheory GlobalTheory.IntTate
open Polynomial GlobalTheory.CycTrace
variable {l : ℕ} [hl : Fact l.Prime] {W : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem solution (hW : IntVal W) (j : ℕ) (hj : 1 ≤ j) (S : Finset (PadicAlgCl l)) :
    ∃ H : Subgroup (PadicAlgCl l ≃ₐ[W] PadicAlgCl l), Small j H ∧ ∀ σ ∈ H, ∀ y ∈ S, σ y = y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, small_top hW j hj, by simp⟩
  | insert α S _ ih =>
    obtain ⟨H, h1, h2⟩ := ih
    refine ⟨_, small_inf j H h1 α, fun σ hσ y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hσ.2
    · exact h2 σ hσ.1 y hy
