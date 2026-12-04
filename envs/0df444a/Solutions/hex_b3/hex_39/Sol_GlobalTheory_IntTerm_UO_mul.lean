-- Prove2me | solution 1 for GlobalTheory.IntTerm.UO_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:42:02.202542+00:00
-- url     : https://prove2.me/submissions/06f84ca7-62ad-46a0-b44e-aad4149fb79a

import Mathlib
import Definitions.hex_49.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IndepOfGqNeZero
import Definitions.hex_5c.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMassConst
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_IntTerm_up_mul
import Theorems.hex_4a.hex_6b.Thm_GlobalTheory_IntTerm_mem_UO_iff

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
theorem _root_.solution (hu : u ∈ UO E r) (hv : v ∈ UO E r) : u * v ∈ UO E r :=
  mem_UO_iff.2 ⟨up_mul hu.1 hv.1, mul_mem (mem_UO_iff.1 hu).2 (mem_UO_iff.1 hv).2⟩
end GlobalTheory.IntTerm
