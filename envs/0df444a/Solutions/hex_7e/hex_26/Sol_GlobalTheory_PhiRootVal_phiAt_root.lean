-- Prove2me | solution 1 for GlobalTheory.PhiRootVal.phiAt_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:54:13.634816+00:00
-- url     : https://prove2.me/submissions/a35fcb7c-4713-4a56-afbf-fd8afc3600a0

import Mathlib
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainLocalDataIntegralOffLevels
import Theorems.hex_3a.hex_e3.Thm_GlobalTheory_PhiRootVal_phiQ_root
import Theorems.hex_18.hex_7b.Thm_GlobalTheory_PhiRootVal_phiG_root
import Theorems.hex_27.hex_74.Thm_GlobalTheory_PhiRootVal_phiGS_root
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.PhiRootVal
variable {K : Type} [Field K]
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace GlobalTheory.PhiRootVal
theorem _root_.solution (sharp : Bool) (i : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (x) :
    RootOrZero (PhiAt (R := R) Ch mu sharp i P x) := by
  unfold PhiAt
  split_ifs
  · exact phiGS_root (x := x) ..
  · exact phiG_root (x := x) ..
  · exact phiQ_root (x := x) ..
end GlobalTheory.PhiRootVal
