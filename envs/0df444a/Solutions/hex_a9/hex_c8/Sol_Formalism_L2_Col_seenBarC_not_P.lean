-- Prove2me | solution 1 for Formalism.L2.Col.seenBarC.not_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:22:57.438068+00:00
-- url     : https://prove2.me/submissions/7d29d1de-2fca-4a4c-b831-1757a1b95413

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_89.hex_5e.Thm_Formalism_L2_Col_not_seen_both
import Theorems.hex_6d.hex_28.Thm_Formalism_L2_Col_pullW_mem_vT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
namespace seenBarC
theorem _root_.solution (hPr : Pr.Ok) {u : Pr.Word} {w : HeightOneSpectrum (𝓞 X.K)} (h : seenBarC Pr u w) (τ : X.Tau)
    (P : {P // P ∈ Pr.vT u}) : ¬ SeesP w τ P.1 := by
  intro hb
  refine not_seen_both hPr u w τ ((pullW_mem_vT hPr u τ w).1 ?_) (h τ)
  rw [show pullW τ w = P.1 from hb]
  exact P.2
end seenBarC
end Formalism.L2.Col
