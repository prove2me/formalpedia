-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.extProd_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:35.247241+00:00
-- url     : https://prove2.me/submissions/750dfe0e-3b5d-4e37-bbef-6656e7d9ce21

import Mathlib
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Theorems.hex_4e.hex_2d.Thm_Formalism_GradedWeylDivisibility_LFockb_fockF_self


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.BasicNotions.SkeletonIndexLemmas Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.REAL (fockF)
variable {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution : ∃ s : ℝ, (∏ τ, fockF (extremal ℂ n (lam τ)) (extremal ℂ n (lam τ))) = (s : ℂ) := by
  refine ⟨∏ τ, (fockF (extremal ℂ n (lam τ)) (extremal ℂ n (lam τ))).re, ?_⟩
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Formalism.GradedWeylDivisibility.LFockb_fockF_self, Complex.ofReal_re]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
