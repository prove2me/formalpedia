-- Prove2me | solution 1 for Formalism.L2.Col.topsP_of_seenBarC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:23:04.484264+00:00
-- url     : https://prove2.me/submissions/7534e6e7-c533-4e91-88f3-1ce6dbdaf20f

import Mathlib
import Definitions.hex_27.hex_89.Def_Formalism_LocalToGlobal_Columns_ScaledRamifiedLattice
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_6d.hex_28.Thm_Formalism_L2_Col_pullW_mem_vT
import Theorems.hex_89.hex_5e.Thm_Formalism_L2_Col_not_seen_both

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
variable {R : Ranks} (W : Wts X Pr.Word R)
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (w : HeightOneSpectrum (𝓞 X.K)) (h : seenBarC Pr u w) :
    topsP W u w = ∅ := by
  classical
  unfold topsP
  exact Finset.filter_false_of_mem fun τ _ h1 => not_seen_both hPr u w τ ((pullW_mem_vT hPr u τ w).1 h1) (h τ)
end Formalism.L2.Col
