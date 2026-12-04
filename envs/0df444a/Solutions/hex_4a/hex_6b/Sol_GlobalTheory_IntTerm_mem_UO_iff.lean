-- Prove2me | solution 1 for GlobalTheory.IntTerm.mem_UO_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:00:25.261414+00:00
-- url     : https://prove2.me/submissions/844c3288-8c3f-4302-b313-06cf5a0cb08b

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_92.hex_20.Thm_GlobalTheory_SgGlob_UO_entry_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable [NumberField E] {σ : E →+* E} {n r : ℕ} {J s : Matrix (Fin n) (Fin n) E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {u v : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Λ M : Submodule (𝓞 E) (Fin n → E)}
namespace GlobalTheory.IntTerm
theorem _root_.solution : u ∈ UO E r ↔ IsUp u ∧ u ∈ triRing E r :=
  ⟨fun h => ⟨h.1, fun a b => ⟨(h.1 a b).1, UO.entry_mem h a b⟩⟩, fun h => ⟨h.1, fun a b _ => (h.2 a b).2⟩⟩
end GlobalTheory.IntTerm
