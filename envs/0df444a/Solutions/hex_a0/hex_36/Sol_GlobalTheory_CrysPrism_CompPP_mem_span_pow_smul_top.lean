-- Prove2me | solution 1 for GlobalTheory.CrysPrism.CompPP.mem_span_pow_smul_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:26:29.849249+00:00
-- url     : https://prove2.me/submissions/0d7ffac6-08a4-48f7-9b31-c70fc6e96fcb

import Mathlib
import Definitions.hex_be.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCastNeZeroPs
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedTwoVariableSubringSubsetGeneratorSetStatement
import Definitions.hex_44.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAdicCompleteDividedTwoVariableSubring

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter
open scoped Formalism.Per
open GlobalTheory GlobalTheory.CrysPrism GlobalTheory.CrysPrism.CompPP
namespace GlobalTheory.CrysPrism.CompPP
theorem _root_.solution {R : Type} [CommRing R] (c x : R) (k : ℕ) :
    x ∈ (Ideal.span {c} ^ k • ⊤ : Submodule R R) ↔ c ^ k ∣ x := by
  change x ∈ Ideal.span {c} ^ k • (⊤ : Ideal R) ↔ _
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
end GlobalTheory.CrysPrism.CompPP
