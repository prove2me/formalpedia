-- Prove2me | solution 1 for GlobalTheory.TraceClasses.conj_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:13:20.363205+00:00
-- url     : https://prove2.me/submissions/aaf4ab89-1c39-440b-9ec8-52fdd18947fe

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_d8.hex_57.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfReciprocalLocalField_invol_algebraMap
import Theorems.hex_5e.hex_ba.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfReciprocalLocalField_invol_invol
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
variable (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
namespace GlobalTheory.TraceClasses
theorem _root_.solution (y : Fld P) :
    IsCMField.complexConj E (Algebra.trace E (Fld P) y) = Algebra.trace E (Fld P) (invol P y) := by
  let σ : Fld P ≃+* Fld P :=
    { (invol P).toRingHom with
      invFun := invol P, left_inv := invol_invol P, right_inv := invol_invol P }
  have := Algebra.trace_eq_of_equiv_equiv (IsCMField.complexConj E).toRingEquiv σ
    (RingHom.ext fun e => (invol_algebraMap P e).symm) y
  rw [this]
  exact (IsCMField.complexConj E).apply_symm_apply _
end GlobalTheory.TraceClasses
