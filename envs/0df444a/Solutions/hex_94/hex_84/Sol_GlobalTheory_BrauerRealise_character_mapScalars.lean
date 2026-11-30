-- Prove2me | solution 1 for GlobalTheory.BrauerRealise.character_mapScalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:43:32.546851+00:00
-- url     : https://prove2.me/submissions/0da7a7bc-d612-4f7f-be56-2e460c9bab9f

import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsCharOfIsPrimitiveRoot
import Definitions.hex_6a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharRealiseOfPrimitiveRootCard
import Theorems.hex_ae.hex_a9.Thm_P2M_GlobalTheory_BrauerRealise_character_eq_trace_toMatrix__c9619a36e4ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.BrauerRealise
variable {G : Type} [Group G] [Fintype G]
namespace GlobalTheory.BrauerRealise
theorem _root_.solution {K k : Type} [Field K] [Field k] (f : K →+* k) {n : ℕ}
    (ρ : Representation K G (Fin n → K)) (g : G) : (mapScalars f ρ).character g = f (ρ.character g) := by
  rw [character_eq_trace_toMatrix', character_eq_trace_toMatrix']
  simp [mapScalars, Matrix.trace, Matrix.diag, map_sum]
end GlobalTheory.BrauerRealise
