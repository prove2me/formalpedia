-- Prove2me | solution 1 for GlobalTheory.IntTerm.Relevant.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:28:52.287858+00:00
-- url     : https://prove2.me/submissions/0e644e40-1a49-44ac-8eeb-ccc45eab2d6d

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_ad.hex_64.Thm_GlobalTheory_IntTerm_LieN_of_mul
import Theorems.hex_38.hex_d0.Thm_GlobalTheory_IntTerm_strict_conj
import Theorems.hex_ff.hex_7d.Thm_GlobalTheory_IntTerm_up_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.IntTerm
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J s Y : Matrix (Fin n) (Fin n) E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {u v A Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
namespace GlobalTheory.IntTerm
namespace Relevant
theorem _root_.solution (h : Relevant σ J P P') (hu : IsUp u) (hv : IsUp v) : Relevant σ J (P * u) (P' * v) := by
  intro Y A A' h1 h2
  have := h _ _ _ (h1.of_mul hu) (h2.of_mul hv)
  rwa [(strict_conj (up_inv hu) hu h1.2.1).2, (strict_conj (up_inv hv) hv h2.2.1).2] at this
end Relevant
end GlobalTheory.IntTerm
