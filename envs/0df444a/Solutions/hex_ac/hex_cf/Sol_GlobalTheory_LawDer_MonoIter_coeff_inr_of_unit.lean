-- Prove2me | solution 1 for GlobalTheory.LawDer.MonoIter.coeff_inr_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:21:59.548285+00:00
-- url     : https://prove2.me/submissions/3dfe322a-f8ac-4c21-bd57-fc22950f6e31

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationCoeffEqZeroOfDegreeLtStatement
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawLeibnizStatement
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
import Theorems.hex_11.hex_cc.Thm_GlobalTheory_LawDer_MonoIter_coeff_subst_zero_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LawDer GlobalTheory.LawDer.MonoIter
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hunit : op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ : Fin d => 0) = fun i => X i)
    (hswap : ∀ i, swap (μ i) = μ i) (i k : Fin d) :
    coeff (Finsupp.single (Sum.inr k) 1) (μ i) = if k = i then 1 else 0 := by
  have hb : HasSubst (Sum.elim (fun i => (X i : MvPowerSeries (Fin d) R)) fun _ : Fin d => 0) :=
    hasSubst_of_constantCoeff_zero (by rintro (j|j) <;> simp)
  have hc : HasSubst (Sum.elim (fun j => (X (Sum.inr j) : MvPowerSeries (Fin d ⊕ Fin d) R))
      (fun j => X (Sum.inl j))) :=
    hasSubst_of_constantCoeff_zero (by rintro (j|j) <;> simp)
  have h1 : subst (Sum.elim (fun _ : Fin d => (0 : MvPowerSeries (Fin d) R)) fun j => X j) (μ i) = X i := by
    have h := congrFun hunit i
    simp only [op, at2] at h
    rw [← hswap i, swap, at2, subst_comp_subst_apply hc hb] at h
    rw [← h]
    congr 1
    funext s
    rcases s with j | j <;> simp [subst_X hb]
  have h2 := coeff_subst_zero_X (μ i) (Finsupp.single k 1)
  rw [h1, Finsupp.mapDomain_single, coeff_X] at h2
  rw [← h2]
  by_cases hki : k = i
  · simp [hki]
  · rw [if_neg, if_neg hki]
    intro h
    exact hki (Finsupp.single_left_injective one_ne_zero h)
