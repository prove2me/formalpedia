-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution.invNorm_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:06:56.769972+00:00
-- url     : https://prove2.me/submissions/eacf1d7e-15e1-4b9b-a71a-d70b84798126

import Mathlib
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_ea.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LRowstLemmas
import Definitions.hex_1b.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TraceSubstitution
import Theorems.hex_78.hex_d5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceSubstitution_fockS_re_pos
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution
open Formalism.GradedWeylDivisibility Formalism.L2.DIV
namespace GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution
theorem _root_.solution {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) :
    invNorm hn ν ⟨hw ℂ hn ν, hwMem ℂ r n hn ν hν⟩ = 1 := by
  rw [invNorm, div_self (fockS_re_pos (hwNe ℂ r n hn ν)).ne', Real.sqrt_one]
end GlobalTheory.IndefiniteRowSideFullHecke.TraceSubstitution
