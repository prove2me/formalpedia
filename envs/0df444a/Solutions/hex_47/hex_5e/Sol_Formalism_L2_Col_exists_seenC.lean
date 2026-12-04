-- Prove2me | solution 1 for Formalism.L2.Col.exists_seenC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:39:43.381047+00:00
-- url     : https://prove2.me/submissions/74dcab2c-a2d1-4ab5-ae52-c3b1ccccd829

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau
import Theorems.hex_ee.hex_76.Thm_Formalism_L2_Col_seenC_of_one
import Theorems.hex_38.hex_f0.Thm_Formalism_L2_Col_owedS_exists_prime
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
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
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) : ∃ w : HeightOneSpectrum (𝓞 X.K), seenC Pr u w := by
  obtain ⟨τ⟩ := hX.nonempty_Tau
  obtain ⟨P, hP⟩ : (Pr.vT u).Nonempty := by
    rw [← Finset.card_pos, hPr.vT_card u]
    exact hX.f_pos
  have hmem : Pr.piT u ∈ P.asIdeal := (mem_divs (hPr.piT_ne_zero u) P).1 hP
  obtain ⟨w, hw⟩ := owedS_exists_prime τ (hPr.piT_ne_zero u)
    (fun hu => P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu))
  exact ⟨w, seenC_of_one hPr ((pullW_mem_vT hPr u τ w).2 hw)⟩
end Formalism.L2.Col
