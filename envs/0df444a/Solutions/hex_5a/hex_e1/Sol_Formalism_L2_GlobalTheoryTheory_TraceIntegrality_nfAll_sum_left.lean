-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.nfAll_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:09:57.584201+00:00
-- url     : https://prove2.me/submissions/dd7712fc-3734-4c02-ae4a-a9f5a89f95ff

import Mathlib
import Definitions.hex_88.hex_74.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColFin
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColInf
import Theorems.hex_91.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_nfAll_add_left
import Theorems.hex_ea.hex_49.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_nfAll_zero_left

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
theorem _root_.solution {κ : Type} (s : Finset κ) (f : κ → MvPolynomial (ι × Fin n × Fin n) ℂ) (q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    nfAll lam (∑ i ∈ s, f i) q = ∑ i ∈ s, nfAll lam (f i) q := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact nfAll_zero_left lam q
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, nfAll_add_left, ih]
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
