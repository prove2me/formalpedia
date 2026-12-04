-- Prove2me | solution 1 for GlobalTheory.DefU.LocRet.exists_ret
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:59:54.882747+00:00
-- url     : https://prove2.me/submissions/7b8a2002-755a-4800-856f-f3761fb0f8b0

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Theorems.hex_dd.hex_c6.Thm_GlobalTheory_DefU_LocRet_continuous_ret
import Theorems.hex_15.hex_79.Thm_GlobalTheory_DefU_LocRet_ret_of_mem
import Theorems.hex_5e.hex_98.Thm_GlobalTheory_DefU_LocRet_commute_ret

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
open GlobalTheory GlobalTheory.DefU GlobalTheory.DefU.LocRet
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (w : HeightOneSpectrum (𝓞 E))
variable {w} {n : ℕ}
namespace GlobalTheory.DefU.LocRet
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (w : HeightOneSpectrum (𝓞 E)) :
    ∃ r : UA E n →* locU n w, Continuous r ∧ (∀ x : locU n w, r x = x) ∧
      ∀ (g : UA E n) (y : locU n w), Commute ((r g : UA E n)⁻¹ * g) (y : UA E n) :=
  ⟨ret w n, continuous_ret, ret_of_mem, commute_ret⟩
end GlobalTheory.DefU.LocRet
