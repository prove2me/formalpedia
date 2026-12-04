-- Prove2me | solution 1 for Formalism.L2.Col.tauOfC_pullW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:32:35.886805+00:00
-- url     : https://prove2.me/submissions/8cdcda08-0bb0-45bb-badc-26494b5d8408

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_ee.hex_76.Thm_Formalism_L2_Col_seenC_of_one
import Theorems.hex_0a.hex_54.Thm_Formalism_L2_Col_tauOfC_unique
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem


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
variable [Nonempty X.Tau]
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (τ : X.Tau)
    (h : pullW τ w ∈ Pr.vT u) : tauOfC w (pullW τ w) = τ :=
  tauOfC_unique hX hPr u w ((seenC_of_one hPr h).T_mem hX hPr) ⟨pullW τ w, h⟩ (Or.inl rfl)
end Formalism.L2.Col
