-- Prove2me | solution 1 for Formalism.L2.Col.twSt_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:37:53.444743+00:00
-- url     : https://prove2.me/submissions/34c92cb0-65c8-41b3-8c0f-a84011b8c029

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_47.hex_5f.Def_Formalism_LocalToGlobal_Columns_WithTopLevGTop
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Theorems.hex_66.hex_0b.Thm_Formalism_L2_Col_twSt_succ_le
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (m2 : ℕ)
open Classical
variable {Ch sel mu cst m2}
namespace Formalism.L2.Col
theorem _root_.solution (hE : twQOff (Pr := Pr) sel mu = ∅) : ∀ j (b b' : (twSt Ch sel mu cst m2 j).β), b = b'
  | 0, _, _ => rfl
  | i + 1, b, b' => by
      revert b b'
      by_cases h1 : i + 1 ≤ m2
      · rw [twSt_succ_le Ch sel mu cst h1]
        intro b b'
        apply Subtype.ext
        funext P
        exact absurd (show P.1 ∈ (∅ : Finset (HeightOneSpectrum (𝓞 X.E))) from hE ▸ P.2) (Finset.notMem_empty _)
      · by_cases h2 : i + 1 = m2 + 1
        · rw [show twSt Ch sel mu cst m2 (i + 1) = twUnitSt _ (i + 1) by rw [twSt, if_neg h1, if_pos h2]]
          intro _ _; rfl
        · rw [show twSt Ch sel mu cst m2 (i + 1) = twEmptySt _ (i + 1) by rw [twSt, if_neg h1, if_neg h2]]
          intro b; exact b.elim
end Formalism.L2.Col
