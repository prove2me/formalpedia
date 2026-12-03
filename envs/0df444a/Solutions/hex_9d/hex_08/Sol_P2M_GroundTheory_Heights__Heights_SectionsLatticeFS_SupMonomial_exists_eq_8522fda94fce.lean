-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_exists_eq_8522fda94fce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:40:50.798225+00:00
-- url     : https://prove2.me/submissions/adf39791-7249-4ac9-8618-81f9d87182ca

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_7c.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PSupMonomial
import Theorems.hex_d8.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_sq_eq_67ee30214d60
import Theorems.hex_69.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_SupMonomial_le_a7eb9c4124de
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_euclideanNorm_pos_7cece0237b7a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.awayDegEquiv_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_ofL
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjSpace.lval_zero
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS
namespace SupMonomial
theorem _root_.solution {N : ℕ} (a : Fin (N + 1) →₀ ℕ) :
    ∃ v : Fin (N + 1) → ℂ, v ≠ 0 ∧
      ‖MvPolynomial.eval v (MvPolynomial.monomial a (1 : ℂ))‖ / norm2 v ^ a.degree =
        √((∏ i, ((a i : ℝ) ^ a i)) / (a.degree : ℝ) ^ a.degree) := by
  rcases Nat.eq_zero_or_pos a.degree with h0 | hpos
  · have ha : a = 0 := (Finsupp.degree_eq_zero_iff a).mp h0
    subst ha
    refine ⟨Pi.single 0 1, by simp [funext_iff, Pi.single_apply], ?_⟩
    simp
  set n := a.degree
  have hnR : (0 : ℝ) < n := by exact_mod_cast hpos
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i, a i ≠ 0 by rw [← Finsupp.degree_eq_sum]; exact hpos.ne')
  set v : Fin (N + 1) → ℂ := fun i => ((√((a i : ℝ) / n) : ℝ) : ℂ)
  have hvi : ∀ i, ‖v i‖ ^ 2 = (a i : ℝ) / n := fun i => by
    simp only [v, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hnR.le)
  have hv : v ≠ 0 := fun h => by
    have := hvi j
    rw [h, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, eq_comm, div_eq_zero_iff] at this
    exact this.elim (fun h' => hj (by exact_mod_cast h')) hnR.ne'
  refine ⟨v, hv, ?_⟩
  have hx : 0 ≤ ‖MvPolynomial.eval v (MvPolynomial.monomial a (1 : ℂ))‖ / norm2 v ^ n :=
    div_nonneg (norm_nonneg _) (pow_nonneg (euclideanNorm_pos hv).le _)
  rw [← Real.sqrt_sq hx, SupMonomial.sq_eq]
  congr 1
  simp only [hvi]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Finsupp.degree_eq_sum, div_self hnR.ne', one_pow, div_one,
    Finset.prod_congr rfl fun i _ => div_pow (a i : ℝ) n (a i), Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
end SupMonomial
end GroundTheory.Heights₂.Heights.SectionsLatticeFS
