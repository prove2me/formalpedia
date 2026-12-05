-- Prove2me | solution 1 for P2M_GlobalTheory_HWL_IoLayer__root_ne_one_2fc2ce950db8
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:36:58.432398+00:00
-- url     : https://prove2.me/submissions/c37daeef-d0aa-4d1b-b989-6df1b2ab821c

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
namespace GlobalTheory.HWL.IoLayer
section Concrete
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)
private theorem portHelper7395595a389a (s : ℕ) : AI.εroot s ^ l ^ s = AI.ε := by
  induction s with
  | zero => simp [LocAinf.εroot]
  | succ s ih =>
    rw [pow_succ', pow_mul, LocAinf.εroot, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]
    exact ih
end Concrete
end GlobalTheory.HWL.IoLayer
end
end


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

private theorem primitiveSecondLocal : IsPrimitiveRoot (AI.ζ 2) (l ^ 2) := by
  have hnot : ¬ AI.ζ 2 ^ l ^ 1 = 1 := by
    rw [pow_one, AI.ζ_succ 1]
    exact AI.ζ_one
  have hfin : AI.ζ 2 ^ l ^ (1 + 1) = 1 := by
    rw [show l ^ (1 + 1) = l * l by ring, pow_mul, AI.ζ_succ 1, AI.ζ_succ 0, AI.ζ_zero]
  have h := orderOf_eq_prime_pow hnot hfin
  rw [show (1 + 1 : ℕ) = 2 from rfl] at h
  rw [← h]
  exact IsPrimitiveRoot.orderOf _


private theorem compatibleRootNontrivialLocal : AI.ε ≠ 1 := by
  classical
  intro hε
  have h2 := AI.ε_coeff 2
  rw [hε, map_one, ← map_one (Ideal.Quotient.mk (Ideal.span {((l : ℕ) : OC l)})), eq_comm,
    Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h2
  obtain ⟨b, hb⟩ := h2
  have hprim := primitiveSecondLocal AI
  have hev := Polynomial.eval_one_cyclotomic_prime_pow (R := OC l) (p := l) 1
  rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim, Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
  set s := primitiveRoots (l ^ 2) (OC l)
  have hfac : ∀ μ ∈ s, ∃ c, 1 - μ = (1 - AI.ζ 2) * c := by
    intro μ hμ
    have hμ' := (mem_primitiveRoots (pow_pos (Fact.out : l.Prime).pos 2)).mp hμ
    obtain ⟨i, -, rfl⟩ := hprim.eq_pow_of_pow_eq_one hμ'.pow_eq_one
    refine ⟨∑ j ∈ Finset.range i, AI.ζ 2 ^ j, ?_⟩
    linear_combination geom_sum_mul (AI.ζ 2) i
  let c : OC l → OC l := fun μ => if h : μ ∈ s then Classical.choose (hfac μ h) else 0
  have hc : ∀ μ ∈ s, 1 - μ = (1 - AI.ζ 2) * c μ := by
    intro μ hμ
    simp only [c, dif_pos hμ]
    exact Classical.choose_spec (hfac μ hμ)
  rw [Finset.prod_congr rfl hc, Finset.prod_mul_distrib, Finset.prod_const] at hev
  have hcard : s.card = l * (l - 1) := by
    rw [hprim.card_primitiveRoots, show l ^ 2 = l ^ (1 + 1) by ring,
      Nat.totient_prime_pow_succ (Fact.out : l.Prime), pow_one]
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have hN : 2 ≤ s.card := by
    rw [hcard]
    have : 1 ≤ l - 1 := by omega
    nlinarith
  have h1 : 1 - AI.ζ 2 = -b * ((l : ℕ) : OC l) := by linear_combination hb
  rw [h1, mul_pow, show s.card = (s.card - 2) + 2 by omega, pow_add, pow_add] at hev
  have hl0 : ((l : ℕ) : OC l) ≠ 0 := by
    intro h0
    apply (Fact.out : ¬ IsUnit ((l : ℕ) : PadicComplexInt l))
    have := congrArg (fun x : OC l => (x : PadicComplex l)) h0
    simp at this
    exact absurd this (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  apply (Fact.out : ¬ IsUnit ((l : ℕ) : PadicComplexInt l))
  refine isUnit_iff_exists_inv.mpr ⟨(-b) ^ (s.card - 2 + 2) *
    ((l : ℕ) : OC l) ^ (s.card - 2) * ∏ μ ∈ s, c μ, ?_⟩
  apply mul_left_cancel₀ hl0
  linear_combination hev


theorem solution (s : ℕ) : AI.εroot s ≠ 1 := fun h =>
  compatibleRootNontrivialLocal AI (by rw [← GlobalTheory.HWL.IoLayer.portHelper7395595a389a AI s, h, one_pow])
