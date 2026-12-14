-- Prove2me | solution 1 for GlobalTheory.T.matrixRowSubstitutionPoly_diagonal_eq_sum_components
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:49:10.631854+00:00
-- url     : https://prove2.me/submissions/768d764a-fa14-48e7-b4c9-311ce4654ffe

import Mathlib
import Definitions.hex_8a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyDiagonalEqSumComponents
import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_bb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyDiagonalEqSumComponentsStatement
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.GenCoef
set_option maxHeartbeats 1000000

theorem solution : ∀ (O : Type) [CommRing O] (N : ℕ) (R : Type) [CommRing R] [Algebra O R] (d : Fin N → R) (D : ℕ) (f : MvPolynomial (Fin N × Fin N) O), f.totalDegree ≤ D → rowSubst O N R (Matrix.diagonal d) f = ∑ w ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (D + 1)), (∏ a, d a ^ w a) • MvPolynomial.map (algebraMap O R) (weightedHomogeneousComponent (rowW N N) w f) := by
  intro O _ N R _ _ d D f hf
  classical
  have hwt : ∀ (s : Fin N × Fin N →₀ ℕ) (a : Fin N),
      (Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) s) a = ∑ b : Fin N, s (a, b) := by
    intro s a
    rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • Formalism.GradedWeylDivisibility.rowW N N i)
        (fun i => zero_smul ℕ _), Finset.sum_apply,
      Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [Formalism.GradedWeylDivisibility.rowW, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro x _ hx
      refine Finset.sum_eq_zero (fun b _ => ?_)
      simp only [Formalism.GradedWeylDivisibility.rowW, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hx), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hdeg : ∀ m ∈ f.support, ∀ a : Fin N, ∑ b : Fin N, m (a, b) ≤ D := by
    intro m hm a
    have h1 := MvPolynomial.le_totalDegree hm
    have h2 : ∑ b : Fin N, m (a, b) ≤ m.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_prod_type]
      exact Finset.single_le_sum (f := fun x => ∑ y, m (x, y)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    omega
  have hg : (fun v : Fin N × Fin N => ∑ b : Fin N, C (Matrix.diagonal d v.1 b) * X (b, v.2)) =
      fun v => (C (d v.1) * X v : MvPolynomial (Fin N × Fin N) R) := by
    funext v
    rw [Finset.sum_eq_single v.1]
    · rw [Matrix.diagonal_apply_eq]
    · intro b _ hb
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), map_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hrs : GlobalTheory.GenCoef.rowSubst O N R (Matrix.diagonal d) =
      aeval (fun v : Fin N × Fin N => (C (d v.1) * X v : MvPolynomial (Fin N × Fin N) R)) := by
    unfold GlobalTheory.GenCoef.rowSubst
    rw [hg]
  have hmono : ∀ (m : Fin N × Fin N →₀ ℕ) (c : O),
      GlobalTheory.GenCoef.rowSubst O N R (Matrix.diagonal d) (monomial m c) =
        (∏ a, d a ^ (Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) m) a) •
          monomial m (algebraMap O R c) := by
    intro m c
    have hprod : m.prod (fun i k => d i.1 ^ k) =
        ∏ a, d a ^ (Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) m) a := by
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type]
      refine Finset.prod_congr rfl (fun a _ => ?_)
      rw [hwt]
      exact Finset.prod_pow_eq_pow_sum Finset.univ (fun b => m (a, b)) (d a)
    have hsplit : (m.prod fun i k => ((C (d i.1) * X i : MvPolynomial (Fin N × Fin N) R)) ^ k) =
        C (m.prod fun i k => d i.1 ^ k) * (m.prod fun i k => (X i : MvPolynomial (Fin N × Fin N) R) ^ k) := by
      rw [map_finsuppProd, ← Finsupp.prod_mul]
      refine Finsupp.prod_congr (fun i _ => ?_)
      rw [mul_pow, map_pow]
    rw [hrs, MvPolynomial.aeval_monomial, hsplit, MvPolynomial.smul_eq_C_mul, MvPolynomial.monomial_eq,
      MvPolynomial.algebraMap_apply, hprod]
    ring
  conv_lhs => rw [MvPolynomial.as_sum f]
  rw [map_sum]
  simp_rw [hmono]
  symm
  calc ∑ w ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (D + 1)), (∏ a, d a ^ w a) •
        MvPolynomial.map (algebraMap O R) (weightedHomogeneousComponent (Formalism.GradedWeylDivisibility.rowW N N) w f)
      = ∑ w ∈ Fintype.piFinset (fun _ : Fin N => Finset.range (D + 1)),
          ∑ m ∈ f.support with Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) m = w,
            (∏ a, d a ^ (Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) m) a) •
              monomial m (algebraMap O R (coeff m f)) := by
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [weightedHomogeneousComponent_apply, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [(Finset.mem_filter.1 hm).2, MvPolynomial.map_monomial]
    _ = ∑ m ∈ f.support, (∏ a, d a ^ (Finsupp.weight (Formalism.GradedWeylDivisibility.rowW N N) m) a) •
          monomial m (algebraMap O R (coeff m f)) := by
        apply Finset.sum_fiberwise_of_maps_to
        intro m hm
        rw [Fintype.mem_piFinset]
        intro a
        rw [Finset.mem_range, hwt]
        have := hdeg m hm a
        omega
