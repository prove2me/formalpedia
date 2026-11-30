-- Prove2me | solution 1 for GlobalTheory.ThetaSpan.sum_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:30:19.81614+00:00
-- url     : https://prove2.me/submissions/92f5c7d7-92b5-41a6-8443-dd62888daa12

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Theorems.hex_b3.hex_e7.Thm_GlobalTheory_TripleIntertwiner_rep_add
import Theorems.hex_3c.hex_d6.Thm_GlobalTheory_TripleIntertwiner_rep_mem
import Theorems.hex_58.hex_2e.Thm_GlobalTheory_TripleIntertwiner_rep_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSpan
open GlobalTheory.TripleIntertwiner
variable {V : Type*} [AddCommGroup V] {F : Type} [AddCommGroup F] [Module ℂ F]
namespace GlobalTheory.ThetaSpan
theorem _root_.solution {M : Type} [AddCommMonoid M] {A₀ A : AddSubgroup V} [Fintype (A ⧸ A₀.addSubgroupOf A)]
    (g : V → M) (hg : ∀ x ∈ A, ∀ l ∈ A, l ∈ A₀ → g (x + l) = g x) {a : V} (ha : a ∈ A) :
    ∑ q : A ⧸ A₀.addSubgroupOf A, g (a + rep q) = ∑ q : A ⧸ A₀.addSubgroupOf A, g (rep q) := by
  let q₀ : A ⧸ A₀.addSubgroupOf A := QuotientAddGroup.mk ⟨a, ha⟩
  rw [← Equiv.sum_comp (Equiv.addLeft q₀) (fun q => g (rep q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨l, hl0, hl, h3⟩ := rep_add q₀ q
  obtain ⟨l', hl0', hl', h4⟩ := rep_mk (B := A₀) (⟨a, ha⟩ : A)
  show _ = g (rep (q₀ + q))
  rw [h3, hg _ (add_mem (rep_mem _) (rep_mem _)) _ hl0 hl, h4, add_right_comm,
    hg _ (add_mem ha (rep_mem _)) _ hl0' hl']
end GlobalTheory.ThetaSpan
