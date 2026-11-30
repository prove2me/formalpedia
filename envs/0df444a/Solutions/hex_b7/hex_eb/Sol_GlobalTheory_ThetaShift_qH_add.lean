-- Prove2me | solution 1 for GlobalTheory.ThetaShift.qH_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:32:13.437914+00:00
-- url     : https://prove2.me/submissions/999e861b-a621-4887-8ac8-8a5c4da417b8

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Theorems.hex_f0.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_left
import Theorems.hex_27.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_right
import Theorems.hex_9c.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_re_swap
import Theorems.hex_f7.hex_a2.Thm_GlobalTheory_GalTheta_Hf_add_left
import Theorems.hex_20.hex_68.Thm_GlobalTheory_GalTheta_Hf_add_right
import Theorems.hex_bb.hex_56.Thm_GlobalTheory_GalTheta_Hf_re_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.ThetaShift
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.ThetaShift
theorem _root_.solution (T : Tor D) (x w : VC D N N') :
    qH D T (x + w) = qH D T x + qH D T w + Real.sqrt D.host.d * (Hf D T x w).re := by
  unfold qH
  rw [Hf_add_left, Hf_add_right, Hf_add_right, Complex.add_re, Complex.add_re, Complex.add_re,
    Hf_re_swap T x w]
  ring
end GlobalTheory.ThetaShift
