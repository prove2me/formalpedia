-- Prove2me | solution 1 for GlobalTheory.CobRel.coeff_prod_addRight
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:53:14.257061+00:00
-- url     : https://prove2.me/submissions/29b8ccde-0bea-4873-8d56-c0591d420712

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_ba.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesSubstCoeffSubMemIdealStatement
import Definitions.hex_75.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFormalGroupLawEvalPointsOfDegreeLeOneStatement
import Definitions.hex_f2.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowFirstAddSecondThreeGroupsStatement
import Definitions.hex_21.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffProdPowSecondAddThirdThreeGroupsStatement
import Definitions.hex_62.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSecondThirdEqZeroStatement
import Definitions.hex_4b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEvalTwoGroupsThreeGroupsEqZeroOfNeZeroStatement
import Definitions.hex_f9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryDegreePartCocycleModIdeal
import Theorems.hex_68.hex_73.Thm_GlobalTheory_BinomRight_sumElim_eq_expo_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobRel

theorem solution : ∀ {R : Type} [CommRing R] {d : ℕ} (α : Fin d ⊕ Fin d →₀ ℕ) (a b e : Fin d →₀ ℕ), coeff (Finsupp.sumElim a (Finsupp.sumElim b e)) (α.prod fun s k => (Sum.elim x1 (fun i => (x2 i + x3 i : MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R)) s) ^ k) = if α = Finsupp.sumElim a (b + e) then (∏ i, ((b + e) i).choose (b i) : R) else 0 := by
  intro R inst d α a b e
  have prod_monomial' {R σ ι : Type} [CommRing R] (s : Finset ι) (n : ι → σ →₀ ℕ) (c : ι → R) :
      ∏ i ∈ s, (monomial (n i) (c i) : MvPowerSeries σ R) =
        monomial (∑ i ∈ s, n i) (∏ i ∈ s, c i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [monomial_zero_eq_C]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, ih, monomial_mul_monomial, Finset.sum_insert hj, Finset.prod_insert hj]
  have add_pow_X' {R σ : Type} [CommRing R] (u v : σ) (k : ℕ) :
      ((X u + X v : MvPowerSeries σ R)) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          monomial (Finsupp.single u j + Finsupp.single v (k - j)) (k.choose j : R) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, ← map_natCast (C (σ := σ) (R := R)),
      ← monomial_zero_eq_C, monomial_mul_monomial, add_zero]
    simp only [one_mul]
  have prod_eq_sum (α : Fin d ⊕ Fin d →₀ ℕ) :
      (α.prod fun s k => (Sum.elim x1 (fun i => (x2 i + x3 i : MvPowerSeries (Fin d ⊕ (Fin d ⊕ Fin d)) R)) s) ^ k) =
        ∑ J ∈ Fintype.piFinset (fun i => Finset.range (α (Sum.inr i) + 1)),
          monomial (GlobalTheory.BinomRight.expo α J) (∏ i, ((α (Sum.inr i)).choose (J i) : R)) := by
    classical
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, x1, x2, x3, X_pow_eq, add_pow_X', prod_monomial']
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [prod_monomial', monomial_mul_monomial, Finset.prod_const_one, one_mul, GlobalTheory.BinomRight.expo]
  classical
  rw [prod_eq_sum, map_sum]
  simp only [coeff_monomial]
  have hmem : ∀ J ∈ Fintype.piFinset (fun i => Finset.range (α (Sum.inr i) + 1)),
      ∀ i, J i ≤ α (Sum.inr i) := fun J hJ i =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hJ i))
  by_cases hα : α = Finsupp.sumElim a (b + e)
  · rw [if_pos hα]
    have hb : ⇑b ∈ Fintype.piFinset (fun i => Finset.range (α (Sum.inr i) + 1)) := by
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_
      rw [hα]; simp
    rw [Finset.sum_eq_single_of_mem (⇑b) hb]
    · rw [if_pos ((GlobalTheory.BinomRight.sumElim_eq_expo_iff α a b e _ (hmem _ hb)).2 ⟨hα, rfl⟩)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hα]; simp
    · intro J hJ hJb
      rw [if_neg fun h => hJb ((GlobalTheory.BinomRight.sumElim_eq_expo_iff α a b e J (hmem J hJ)).1 h).2]
  · rw [if_neg hα]
    refine Finset.sum_eq_zero fun J hJ => ?_
    rw [if_neg fun h => hα ((GlobalTheory.BinomRight.sumElim_eq_expo_iff α a b e J (hmem J hJ)).1 h).1]
