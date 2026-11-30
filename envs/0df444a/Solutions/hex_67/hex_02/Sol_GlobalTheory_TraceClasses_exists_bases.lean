-- Prove2me | solution 1 for GlobalTheory.TraceClasses.exists_bases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:31:53.676081+00:00
-- url     : https://prove2.me/submissions/f475a124-9313-4b71-9f81-b964edcd0459

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_a9.hex_4a.Thm_GlobalTheory_TraceClasses_exists_add_mul
import Theorems.hex_1c.hex_aa.Thm_GlobalTheory_TraceClasses_exists_basis_theta
import Theorems.hex_d5.hex_ad.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfReciprocalLocalField_finrank_fld
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two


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
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ)
include h0 hθ
namespace GlobalTheory.TraceClasses
theorem _root_.solution : ∃ (b : Module.Basis (Fin r) (maximalRealSubfield E) (plus P)) (B : Module.Basis (Fin r) E (Fld P)),
    ∀ i, B i = b i := by
  obtain ⟨e, -⟩ := exists_basis_theta P h0 hθ
  have h1 := Module.finrank_mul_finrank (maximalRealSubfield E) (plus P) (Fld P)
  have h2 := Module.finrank_mul_finrank (maximalRealSubfield E) E (Fld P)
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin] at h1
  rw [finrank_fld, Algebra.IsQuadraticExtension.finrank_eq_two] at h2
  let b := Module.finBasisOfFinrankEq (maximalRealSubfield E) (plus P) (n := r) (by omega)
  have hb : ∀ a : plus P, (a : Fld P) ∈ Submodule.span E (Set.range fun i => (b i : Fld P)) := fun a => by
    rw [← b.sum_repr a, AddSubmonoidClass.coe_finset_sum]
    exact sum_mem fun i _ => Submodule.smul_mem _ (b.repr a i : E) (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨b, basisOfTopLeSpanOfCardEqFinrank (fun i => (b i : Fld P)) (fun y _ => ?_)
    (by rw [finrank_fld, Fintype.card_fin]), fun i => congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..) i⟩
  obtain ⟨a, c, rfl⟩ := exists_add_mul P h0 hθ y
  refine add_mem (hb a) ?_
  rw [mul_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hb c)
end GlobalTheory.TraceClasses
