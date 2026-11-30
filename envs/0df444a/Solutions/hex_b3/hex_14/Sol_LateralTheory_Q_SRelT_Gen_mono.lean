-- Prove2me | solution 1 for LateralTheory.Q.SRelT.Gen.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:03:26.980488+00:00
-- url     : https://prove2.me/submissions/51cee6af-3add-42ee-85bf-08c9441d8a4f

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
namespace LateralTheory.Q.SRelT
namespace Gen
theorem _root_.solution {M : Type} [AddCommGroup M] {r s : ℕ} (h : Gen M r) (hs : r ≤ s) : Gen M s := by
  obtain ⟨F, _, h1, h2, h3, f, hf⟩ := h
  exact ⟨F, inferInstance, h1, h2, h3.trans hs, f, hf⟩
end Gen
end LateralTheory.Q.SRelT
