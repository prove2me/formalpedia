-- Prove2me | solution 1 for GlobalTheory.IntTerm.Relevant.isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:30:47.10616+00:00
-- url     : https://prove2.me/submissions/cc89ebae-9a1f-48b2-b875-0a9e21c686a8

import Mathlib
import Definitions.hex_83.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MulVecMemLatMap
import Definitions.hex_5f.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PrimInIffSubsingleton
import Theorems.hex_9b.hex_ae.Thm_GlobalTheory_IntTerm_LieN_of_isom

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
theorem _root_.solution (hJ : IsUnit J.det) (hs : IsUn σ J s) (h : Relevant σ J P P') :
    Relevant σ J (s * P) (s * P') := fun _ _ _ h1 h2 => h _ _ _ (h1.of_isom hJ hs) (h2.of_isom hJ hs)
end Relevant
end GlobalTheory.IntTerm
