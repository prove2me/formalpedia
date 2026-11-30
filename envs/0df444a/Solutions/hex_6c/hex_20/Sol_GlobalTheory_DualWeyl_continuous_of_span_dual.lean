-- Prove2me | solution 1 for GlobalTheory.DualWeyl.continuous_of_span_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:42:27.80473+00:00
-- url     : https://prove2.me/submissions/9cccfc43-4af8-41c8-8681-960597d49806

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
variable {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl
theorem _root_.solution {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [TopologicalSpace T] (s : Set (Module.Dual ℂ V)) (hs : Submodule.span ℂ s = ⊤) (F : T → V)
    (h : ∀ l ∈ s, Continuous fun t => l (F t)) : Continuous F := by
  have hl : ∀ l : Module.Dual ℂ V, Continuous fun t => l (F t) := by
    intro l
    have hl : l ∈ Submodule.span ℂ s := hs ▸ Submodule.mem_top
    induction hl using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact continuous_const
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact hx.const_smul c
  let b := Module.finBasis ℂ V
  have : F = fun t => ∑ i, b.coord i (F t) • b i := funext fun t => (b.sum_repr _).symm
  rw [this]
  exact continuous_finsetSum _ fun i _ => (hl _).smul continuous_const
end GlobalTheory.DualWeyl
