-- Prove2me | solution 1 for GlobalTheory.FreeCoh.finite_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:22:23.695607+00:00
-- url     : https://prove2.me/submissions/03008f50-36c3-4bc8-9ab2-5396a8bdde05

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Theorems.hex_18.hex_b6.Thm_GlobalTheory_FreeCoh_exists_inj_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
variable {O : Type} [CommRing O] {lam : O}
namespace GlobalTheory.FreeCoh
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] (hl : Irreducible lam)
    (P : ∀ (X : Type) [AddCommGroup X] [Module O X], Prop)
    (h0 : ∀ (X : Type) [AddCommGroup X] [Module O X] [Subsingleton X], P X)
    (h1 : ∀ (X Y : Type) [AddCommGroup X] [Module O X] [Finite X] [AddCommGroup Y] [Module O Y]
      (i : (O ⧸ Ideal.span {lam}) →ₗ[O] X) (p : X →ₗ[O] Y), Function.Injective i → Function.Exact i p →
      Function.Surjective p → P Y → P X)
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] : P X := by
  induction hn : Nat.card X using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    rcases subsingleton_or_nontrivial X with h | h
    · exact h0 X
    obtain ⟨i, hi⟩ := exists_inj_res hl X
    have : Finite (X ⧸ LinearMap.range i) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
    refine h1 X (X ⧸ LinearMap.range i) i (Submodule.mkQ _) hi (LinearMap.exact_map_mkQ_range i)
      (Submodule.mkQ_surjective _) (ih _ ?_ _ rfl)
    have hc := Submodule.card_eq_card_quotient_mul_card (LinearMap.range i)
    have : Nontrivial (O ⧸ Ideal.span {lam}) :=
      Ideal.Quotient.nontrivial_iff.mpr (by rw [Ne, Ideal.span_singleton_eq_top]; exact hl.not_isUnit)
    have : Nontrivial (LinearMap.range i) := (LinearEquiv.ofInjective i hi).symm.toEquiv.nontrivial
    have h2 : 1 < Nat.card (LinearMap.range i) := Finite.one_lt_card
    have h3 : 0 < Nat.card (X ⧸ LinearMap.range i) := Nat.card_pos
    rw [← hn, hc]
    nlinarith
end GlobalTheory.FreeCoh
