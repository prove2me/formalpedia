-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_monoInner_eq_zero_f838c78b8777
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:46:49.015937+00:00
-- url     : https://prove2.me/submissions/96e1481d-0df7-40a2-a76b-6fae8ff1b079

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_a7.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_IntegralMonoInnerEqZero
import Theorems.hex_28.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_monoInner_mk_b2ae4927d8c8
import Theorems.hex_8c.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_continuous_monoInner_rep_7accef487f99
import Theorems.hex_49.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_integral_fsMeasure_eq_ec2827c843b0
import Theorems.hex_a1.hex_73.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_L2MonomialOrthogonality_eval_chartVec_monomial_525a6ac958a7
import Theorems.hex_73.hex_bf.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_awayDegEquiv_apply
import Theorems.hex_d1.hex_db.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_add
import Theorems.hex_20.hex_73.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_ofL
import Theorems.hex_9a.hex_8c.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_sub
import Theorems.hex_a7.hex_26.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_lval_zero
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_9e.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_CP_fsVolumeDensity_eq_c18037e5db90
import Theorems.hex_e5.hex_59.Thm_P2M_GroundTheory_Heights__Heights_CP_normSq2_chartVec_68666587fbed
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField GroundTheory.Arith.SchemeCoh
  MeasureTheory MvPolynomial TensorProduct
open scoped LinearAlgebra.Projectivization
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme
open GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
theorem _root_.solution {a b : Fin (N + 1) →₀ ℕ} (hab : a ≠ b)
    (hb : b.degree = a.degree) :
    ∫ x, monoInner a.degree a b x.rep ∂CP.fsMeasure N = 0 := by

  obtain ⟨k, hk⟩ : ∃ k : Fin N, a k.succ ≠ b k.succ := by
    by_contra! h
    apply hab
    have hdeg : ∀ c : Fin (N + 1) →₀ ℕ, c.degree = c 0 + ∑ j : Fin N, c j.succ := fun c => by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    have h0 : a 0 = b 0 := by
      have h1 := hdeg a
      have h2 := hdeg b
      simp only [h] at h1
      omega
    ext i
    exact Fin.cases h0 (fun j => h j) i
  set p := a k.succ with hp
  set q := b k.succ with hq
  set θ : ℝ := Real.pi / ((q : ℝ) - p) with hθ
  set u : Circle := Circle.exp θ with hu
  have hlam : starRingEnd ℂ (u : ℂ) ^ p * (u : ℂ) ^ q = -1 := by
    have hqp : ((q : ℂ) - p) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hk))
    rw [hu, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    have h1 : (θ : ℂ) * ((q : ℂ) - p) = Real.pi := by
      rw [hθ]
      push_cast
      field_simp
    have h2 : (p : ℂ) * (starRingEnd ℂ) (↑θ * Complex.I) + (q : ℂ) * (↑θ * Complex.I) =
        Real.pi * Complex.I := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination Complex.I * h1
    rw [h2, Complex.exp_pi_mul_I]

  let c : Fin N → Circle := fun j => if j = k then u else 1
  have hc : ∀ j, (c j : ℂ) = if j = k then (u : ℂ) else 1 := fun j => by
    by_cases hj : j = k <;> simp [c, hj]
  let T : (Fin N → ℂ) ≃ₜ (Fin N → ℂ) :=
    Homeomorph.piCongrRight fun j => (rotation (c j)).toHomeomorph
  have hT : ∀ z j, T z j = c j * z j := fun z j => rfl
  have hTm : MeasurePreserving T volume volume :=
    measurePreserving_pi (fun _ => volume) (fun _ => volume)
      fun j => (rotation (c j)).measurePreserving
  have hnorm : ∀ z j, ‖T z j‖ = ‖z j‖ := fun z j => by
    rw [hT, norm_mul, Circle.norm_coe, one_mul]
  have hprod : ∀ (m : Fin (N + 1) →₀ ℕ) (z : Fin N → ℂ),
      eval (CP.chartVec 0 (T z)) (monomial m (1 : ℂ)) =
        (u : ℂ) ^ m k.succ * eval (CP.chartVec 0 z) (monomial m (1 : ℂ)) := fun m z => by
    rw [eval_chartVec_monomial, eval_chartVec_monomial]
    simp only [hT, mul_pow, Finset.prod_mul_distrib, hc, ite_pow, one_pow, Finset.prod_ite_eq',
      Finset.mem_univ, if_true]

  set G : (Fin N → ℂ) → ℂ := fun z =>
    (CP.fsVolumeDensity 0 z : ℂ) * monoInner a.degree a b (CP.chartVec 0 z) with hG
  have hGT : ∀ z, G (T z) = -G z := fun z => by
    have hdens : CP.fsVolumeDensity (N := N) 0 (T z) = CP.fsVolumeDensity 0 z := by
      rw [CP.fsVolumeDensity_eq, CP.fsVolumeDensity_eq, normSqSum, normSqSum]
      simp only [hnorm]
    have hn2 : norm2 (CP.chartVec 0 (T z)) = norm2 (CP.chartVec 0 z) := by
      rw [norm2, norm2, CP.normSq2_chartVec, CP.normSq2_chartVec]
      simp only [hnorm]
    simp only [hG, hdens, monoInner, hn2, hprod, map_mul, map_pow]
    rw [← hp, ← hq]
    linear_combination (CP.fsVolumeDensity 0 z : ℂ) *
      (starRingEnd ℂ (eval (CP.chartVec 0 z) (monomial a (1 : ℂ))) *
        eval (CP.chartVec 0 z) (monomial b (1 : ℂ)) /
          ((norm2 (CP.chartVec 0 z) ^ (2 * a.degree) : ℝ) : ℂ)) * hlam
  have hint : ∫ x, monoInner a.degree a b x.rep ∂CP.fsMeasure N = ∫ z, G z := by
    rw [integral_fsMeasure_eq _ (continuous_monoInner_rep rfl hb)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hG, CP.chartInv, monoInner_mk rfl hb]
  have hinv : ∫ z, G z = -∫ z, G z := by
    calc ∫ z, G z = ∫ z, G (T z) := (hTm.integral_comp T.measurableEmbedding G).symm
      _ = ∫ z, -G z := by simp only [hGT]
      _ = -∫ z, G z := integral_neg _
  rw [hint]
  linear_combination hinv / 2
end GroundTheory.Heights₂.Heights.SectionsLatticeFS.L2MonomialOrthogonality
