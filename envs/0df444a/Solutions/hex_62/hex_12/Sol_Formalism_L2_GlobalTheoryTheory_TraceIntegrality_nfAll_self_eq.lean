-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nfAll_self_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:56.039841+00:00
-- url     : https://prove2.me/submissions/f174e7d9-e0f4-47d8-808a-099c84ba6aaf

import Definitions.hex_90.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CfMemTwId
import Definitions.hex_f9.hex_c3.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_NfAllSelfEq
import Theorems.hex_cd.hex_61.Thm_Formalism_L2_Col_nfL_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain MvPolynomial
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col Formalism.BasicNotions.SkeletonIndexLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (p : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    nfAll lam p p = ((fockN p / extremalFockNormProduct lam : ℝ) : ℂ) := by
  exact nfL_self lam p
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
