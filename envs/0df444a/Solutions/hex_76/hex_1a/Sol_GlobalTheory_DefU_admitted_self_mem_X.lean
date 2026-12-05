-- Prove2me | solution 1 for GlobalTheory.DefU.admitted.self_mem_X
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:16:41.202259+00:00
-- url     : https://prove2.me/submissions/0e7a5fb6-6068-495f-8078-441d88ba10a1

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
import Definitions.hex_01.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryAdmissibleFiniteMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
noncomputable section
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.admitted
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (φ : UA E n → ℂ) : φ ∈ X φ := by
  have h : RU E n ((1 : infU E n) : UA E n) φ = φ := by
    funext g
    simp
  have hm : RU E n ((1 : infU E n) : UA E n) φ ∈ X φ := Submodule.subset_span ⟨1, rfl⟩
  rwa [h] at hm
