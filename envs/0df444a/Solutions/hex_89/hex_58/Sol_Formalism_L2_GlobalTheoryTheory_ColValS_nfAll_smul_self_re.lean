-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.nfAll_smul_self_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:23:54.366679+00:00
-- url     : https://prove2.me/submissions/6e4dbdd3-fd15-42be-a45e-9cd99f274976

import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_56.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_NfAllSmulSelfRe
import Theorems.hex_68.hex_b9.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_nfAll_smul_left
import Theorems.hex_fc.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_nfAll_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (lam : ι → DomWeight n) (a : ℂ) (q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    (Formalism.MainNotions.flipTwoThree.nfAll lam (a • q) (a • q)).re = ‖a‖ ^ 2 * (Formalism.MainNotions.flipTwoThree.nfAll lam q q).re := by
  rw [Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nfAll_smul_left, Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nfAll_smul_right, ← mul_assoc, Complex.mul_conj,
    Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
end Formalism.L2.GlobalTheoryTheory.ColValS
