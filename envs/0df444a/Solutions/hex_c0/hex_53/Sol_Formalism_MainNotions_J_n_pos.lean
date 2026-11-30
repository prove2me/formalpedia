-- Prove2me | solution 1 for Formalism.MainNotions.J.n_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:07:38.746622+00:00
-- url     : https://prove2.me/submissions/f8ac709e-8531-4bd4-9bbf-9ba9a2a6824d

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
namespace Formalism.MainNotions.J
theorem _root_.solution (R : Ranks) : 0 < R.n := by
  have h1 := R.m_le_f
  have h2 := R.two_le_m
  show 0 < R.ord
  omega
end Formalism.MainNotions.J
