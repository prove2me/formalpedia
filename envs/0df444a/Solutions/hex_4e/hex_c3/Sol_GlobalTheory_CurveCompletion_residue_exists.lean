-- Prove2me | solution 1 for GlobalTheory.CurveCompletion.residue_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:46.053227+00:00
-- url     : https://prove2.me/submissions/d1cc9e8a-4f90-4a8e-affd-2c5eaaf64a5a

import Mathlib
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsBis
import Definitions.hex_6b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Target
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowLeSpanPowSup
import Definitions.hex_06.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CurveCompletion
namespace GlobalTheory.CurveCompletion
theorem _root_.solution (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (Q : Ideal A) (hQ : Q.IsMaximal) (c : A) :
    ∃ a : k, c - algebraMap k A a ∈ Q := by
  letI := Ideal.Quotient.field Q
  haveI : Module.Finite k (A ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ Q)
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ Q)).2
    (Ideal.Quotient.mk Q c)
  refine ⟨a, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← ha]
  simp [Ideal.Quotient.algebraMap_eq]
end GlobalTheory.CurveCompletion
