-- Prove2me | solution 1 for GlobalTheory.ThetaShift.qH_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:47:16.665785+00:00
-- url     : https://prove2.me/submissions/0710d2ff-29eb-4d4e-8fd8-dee311fc47d0

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Theorems.hex_2c.hex_0c.Thm_GlobalTheory_ThetaShift_Hf_nsmul_left
import Theorems.hex_26.hex_dd.Thm_GlobalTheory_ThetaShift_Hf_nsmul_right
import Theorems.hex_fd.hex_54.Thm_GlobalTheory_GalTheta_Hf_nsmul_left
import Theorems.hex_c6.hex_3d.Thm_GlobalTheory_GalTheta_Hf_nsmul_right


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
theorem _root_.solution (T : Tor D) (n : ℕ) (x : VC D N N') :
    qH D T (n • x) = (n : ℝ) ^ 2 * qH D T x := by
  unfold qH
  rw [Hf_nsmul_left, Hf_nsmul_right, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul]
  ring
end GlobalTheory.ThetaShift
