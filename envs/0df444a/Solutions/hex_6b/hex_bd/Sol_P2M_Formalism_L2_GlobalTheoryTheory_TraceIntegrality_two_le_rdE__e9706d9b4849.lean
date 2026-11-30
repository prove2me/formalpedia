-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_two_le_rdE__e9706d9b4849
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:48.623437+00:00
-- url     : https://prove2.me/submissions/cde635ad-1936-450a-8ea7-26aba29b5f3a

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) : 2 ≤ D.host.rdE := by
  have h := (Formalism.BasicNotions.factRd D.R D.host).2.2
  have hf : (2 : ℝ) ≤ D.R.f := by
    have : 2 ≤ D.R.f := Nat.le_mul_of_pos_right 2 D.R.ord_pos
    exact_mod_cast this
  have h0 : 0 ≤ D.host.rdE := by
    refine le_trans ?_ (Formalism.BasicNotions.factRd D.R D.host).1
    positivity
  nlinarith
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
