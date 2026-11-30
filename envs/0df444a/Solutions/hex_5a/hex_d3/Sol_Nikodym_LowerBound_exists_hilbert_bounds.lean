-- Prove2me | solution 1 for Nikodym.LowerBound.exists_hilbert_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:59:05.368158+00:00
-- url     : https://prove2.me/submissions/c369003c-7832-4135-8c7c-4512bb31564f

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_bb.hex_5f.Thm_Nikodym_LowerBound_exists_dehom_notMem_pointIdeal
import Theorems.hex_88.hex_bd.Thm_Nikodym_LowerBound_sum_choose_le_homHilbert
import Theorems.hex_07.hex_fa.Thm_Nikodym_LowerBound_homHilbert_le_rank_mul_choose
import Theorems.hex_85.hex_00.Thm_Nikodym_LowerBound_exists_conductor_of_pow_idealOfVars_le
import Theorems.hex_1b.hex_dd.Thm_Nikodym_LowerBound_exists_homogeneous_conductor
import Theorems.hex_ff.hex_7f.Thm_Nikodym_LowerBound_exists_homogeneous_fraction_basis
import Theorems.hex_4f.hex_6d.Thm_Nikodym_LowerBound_exists_linear_normalization
import Theorems.hex_12.hex_15.Thm_Nikodym_LowerBound_faithfulSMul_of_halg
import Theorems.hex_8e.hex_b1.Thm_Nikodym_LowerBound_homHilbert_homogenization
import Theorems.hex_f2.hex_ce.Thm_Nikodym_LowerBound_homogenization_isHomogeneous
import Theorems.hex_f0.hex_79.Thm_Nikodym_LowerBound_homogenization_ne_top
import Theorems.hex_37.hex_10.Thm_Nikodym_LowerBound_pos_of_basis_fractionRing
import Theorems.hex_c2.hex_64.Thm_Nikodym_LowerBound_quotDim_homogenization


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
attribute [local instance] FractionRing.liftAlgebra fracModule
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    ∃ (Δ : ℕ) (e : Fin Δ → ℕ), 0 < Δ ∧
      (∀ t, ∑ i ∈ Finset.univ.filter (fun i ↦ e i ≤ t),
        (t - e i + quotDim I).choose (quotDim I) ≤ hilbert I t) ∧
      (∀ t, hilbert I t ≤ Δ * (t + quotDim I).choose (quotDim I)) := by
  set k := quotDim I
  set J := homogenization I
  have hJne : J ≠ ⊤ := homogenization_ne_top I Ideal.IsPrime.ne_top'
  have hJh := homogenization_isHomogeneous I
  have hdim : quotDim J = k + 1 := quotDim_homogenization I
  have hnorm := exists_linear_normalization J hJne hJh
  rw [hdim] at hnorm
  obtain ⟨y, hy, hinj, N, hN⟩ := hnorm
  letI : Algebra (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin (d + 1)) K ⧸ J) :=
    (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom.toAlgebra
  have halg : algebraMap (MvPolynomial (Fin (k + 1)) K) (MvPolynomial (Fin (d + 1)) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom :=
    RingHom.algebraMap_toAlgebra _
  haveI := faithfulSMul_of_halg halg hinj
  obtain ⟨Δ, r, e, hr, hli, b, hb⟩ := exists_homogeneous_fraction_basis hJh hy hN halg
  obtain ⟨c, hc0, hc⟩ := exists_conductor_of_pow_idealOfVars_le hJh hy hN halg ⟨b, hb⟩
  obtain ⟨c', γ, hc'0, hc'h, hc'⟩ := exists_homogeneous_conductor hJh hy halg hr hc0 hc
  obtain ⟨a, ha⟩ := exists_dehom_notMem_pointIdeal hc'h hc'0
  refine ⟨Δ, e, pos_of_basis_fractionRing b, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← homHilbert_homogenization I t]
    exact sum_choose_le_homHilbert hy halg hr hli rfl t
  · rw [← homHilbert_homogenization I t]
    exact homHilbert_le_rank_mul_choose hJh hy hN halg hli b hb hc'0 hc' ha t
end Nikodym.LowerBound
