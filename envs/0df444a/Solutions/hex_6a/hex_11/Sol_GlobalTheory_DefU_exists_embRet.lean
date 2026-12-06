-- Prove2me | solution 1 for GlobalTheory.DefU.exists_embRet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:45:11.520618+00:00
-- url     : https://prove2.me/submissions/25c315fa-21fc-4c73-8bac-6f2d3aabf7b0

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryArchimedean
import Theorems.hex_f2.hex_7d.Thm_GlobalTheory_DefU_continuous_embRet
import Theorems.hex_29.hex_fe.Thm_GlobalTheory_DefU_embRet_apply
import Theorems.hex_fe.hex_02.Thm_GlobalTheory_DefU_commute_embRet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open GlobalTheory GlobalTheory.DefU
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.DefU
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (τ : E →+* ℂ),
    ∃ r : UA E n →* embU n τ, Continuous r ∧ (∀ x : embU n τ, r x = x) ∧
      ∀ (g : UA E n) (y : embU n τ), Commute ((r g : UA E n)⁻¹ * g) (y : UA E n) :=
  fun _ _ _ _ _ τ => ⟨embRet τ, continuous_embRet τ, embRet_apply τ, commute_embRet τ⟩
end GlobalTheory.DefU
