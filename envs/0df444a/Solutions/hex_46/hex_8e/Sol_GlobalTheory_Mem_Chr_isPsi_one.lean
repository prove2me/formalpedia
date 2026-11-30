-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.isPsi_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:44.528337+00:00
-- url     : https://prove2.me/submissions/57ec4702-ea38-4e69-b728-96351eb5e4fa

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_87.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ValuedAlgebraMapEqOne
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Theorems.hex_82.hex_dd.Thm_GlobalTheory_Mem_Chr_isClsF_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {R : Ranks} {H : Formalism.BasicNotions.Host R}
namespace GlobalTheory.Mem.Chr
theorem _root_.solution (l : ℕ) : IsPsi (H := H) l ∅ (1 : HChar H.E) where
  ord := ⟨0, one_pow _⟩
  triv := isClsF_one.triv
  tame := fun _ _ _ _ => rfl
  ram := fun v => ⟨fun _ => Finset.notMem_empty v, fun _ _ _ => rfl⟩
  atl := fun _ _ _ => rfl
  split := fun _ hv => absurd hv (Finset.notMem_empty _)
end GlobalTheory.Mem.Chr
