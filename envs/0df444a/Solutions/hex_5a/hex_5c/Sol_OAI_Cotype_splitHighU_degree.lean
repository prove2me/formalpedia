-- Prove2me | solution 1 for OAI.Cotype.splitHighU_degree
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T21:24:11.466408+00:00
-- url     : https://prove2.me/submissions/d549b0a0-decf-45f5-b503-0c380db0cc80

import Mathlib
import Definitions.hex_92.hex_f0.Def_Cotype
import Definitions.hex_d1.hex_d4.Def_OAI_Analysis_Cotype_ComplexDualLift
import Definitions.hex_84.hex_2c.Def_OAI_Analysis_Cotype_Cube
import Definitions.hex_65.hex_30.Def_OAI_Analysis_Cotype_Target
import Definitions.hex_7d.hex_c6.Def_OAI_Analysis_Cotype_Moments
import Definitions.hex_a7.hex_2c.Def_OAI_Analysis_Cotype_Fourier
import Definitions.hex_0b.hex_cd.Def_OAI_Analysis_Cotype_ScalarWalsh
import Definitions.hex_3f.hex_f6.Def_OAI_Analysis_Cotype_VectorWalsh
import Definitions.hex_13.hex_ae.Def_OAI_Analysis_Cotype_WalshNorm
import Definitions.hex_c4.hex_bc.Def_OAI_Analysis_Cotype_WalshCoordinates
import Definitions.hex_f0.hex_05.Def_OAI_Analysis_Cotype_WalshDuality
import Definitions.hex_e7.hex_e2.Def_OAI_Analysis_Cotype_CubeNoise
import Definitions.hex_55.hex_df.Def_OAI_Analysis_Cotype_ProjectionProducts
import Definitions.hex_ae.hex_d7.Def_OAI_Analysis_Cotype_UniformL1
import Definitions.hex_62.hex_f4.Def_OAI_Analysis_Cotype_BConvexity
import Definitions.hex_88.hex_06.Def_OAI_Analysis_Cotype_ProjectionAverages
import Definitions.hex_aa.hex_cc.Def_OAI_Analysis_Cotype_ProjectionSemigroup
import Definitions.hex_19.hex_f5.Def_OAI_Analysis_Cotype_ProjectionSemigroupBasics
import Definitions.hex_fb.hex_73.Def_OAI_Analysis_Cotype_ProjectionSpectrum
import Definitions.hex_aa.hex_da.Def_OAI_Analysis_Cotype_ComplexProjectionPolynomial
import Definitions.hex_33.hex_9d.Def_OAI_Analysis_Cotype_ComplexProjectionSpectrum
import Definitions.hex_79.hex_9d.Def_OAI_Analysis_Cotype_ProjectionGenerator
import Definitions.hex_04.hex_e9.Def_OAI_Analysis_Cotype_PowerGapInverse
import Definitions.hex_40.hex_b2.Def_OAI_Analysis_Cotype_ExponentialIntegral
import Definitions.hex_65.hex_c5.Def_OAI_Analysis_Cotype_ProjectionResolvent
import Definitions.hex_96.hex_7d.Def_OAI_Analysis_Cotype_SectorResolvent
import Definitions.hex_75.hex_df.Def_OAI_Analysis_Cotype_FiniteContour
import Definitions.hex_d0.hex_f0.Def_OAI_Analysis_Cotype_NoiseHypercontractivity
import Definitions.hex_9d.hex_47.Def_OAI_Analysis_Cotype_QuadraticTypeTensor
import Definitions.hex_63.hex_d3.Def_OAI_Analysis_Cotype_WalshAmplification
import Definitions.hex_df.hex_a7.Def_OAI_Analysis_Cotype_FiniteL2Dual
import Definitions.hex_fc.hex_44.Def_OAI_Analysis_Cotype_DualMomentLifts
import Definitions.hex_96.hex_79.Def_OAI_Analysis_Cotype_FiniteSupDual
import Definitions.hex_fd.hex_c9.Def_OAI_Analysis_Cotype_PrimalMomentLifts
import Definitions.hex_ee.hex_eb.Def_OAI_Analysis_Cotype_CotypeAmplification
import Definitions.hex_9a.hex_93.Def_OAI_Analysis_Cotype_TypeCotypeDuality
import Definitions.hex_c1.hex_1f.Def_OAI_Analysis_Cotype_Rectangles
import Definitions.hex_6f.hex_bf.Def_OAI_Analysis_Cotype_BinaryRank
import Definitions.hex_d5.hex_30.Def_OAI_Analysis_Cotype_BiasedFourier
import Definitions.hex_53.hex_89.Def_OAI_Analysis_Cotype_Damping
import Definitions.hex_ab.hex_83.Def_OAI_Analysis_Cotype_WalshExactPairing
import Definitions.hex_cb.hex_0f.Def_OAI_Analysis_Cotype_WalshSymmetry
import Definitions.hex_b2.hex_21.Def_OAI_Analysis_Cotype_CubeCoordinateProjections
import Definitions.hex_39.hex_dc.Def_OAI_Analysis_Cotype_CubeFirstChaos
import Definitions.hex_10.hex_ea.Def_OAI_Analysis_Cotype_FrameOrbit
import Definitions.hex_ea.hex_93.Def_OAI_Analysis_Cotype_BinaryCoordinates
import Definitions.hex_2f.hex_61.Def_OAI_Analysis_Cotype_WalshFrameOrbit
import Definitions.hex_27.hex_b6.Def_OAI_Analysis_Cotype_FrameFeasibility
import Definitions.hex_29.hex_4c.Def_OAI_Analysis_Cotype_EquivariantLifts
import Definitions.hex_27.hex_bb.Def_OAI_Analysis_Cotype_DualAction
import Definitions.hex_10.hex_67.Def_OAI_Analysis_Cotype_EquivariantPairing
import Definitions.hex_73.hex_1f.Def_OAI_Analysis_Cotype_FrameLifts
import Definitions.hex_19.hex_e0.Def_OAI_Analysis_Cotype_L2MomentLifts
import Definitions.hex_31.hex_7e.Def_OAI_Analysis_Cotype_FiniteLevelTower
import Definitions.hex_36.hex_76.Def_OAI_Analysis_Cotype_WeightedCompact
import Definitions.hex_60.hex_b4.Def_OAI_Analysis_Cotype_CompactQuotient
import Definitions.hex_65.hex_dd.Def_OAI_Analysis_Cotype_GrowthTuplePairing
import Definitions.hex_17.hex_eb.Def_OAI_Analysis_Cotype_PatternPairing
import Definitions.hex_f4.hex_5d.Def_OAI_Analysis_Cotype_TaggedFrames
import Definitions.hex_d4.hex_11.Def_OAI_Analysis_Cotype_CoefficientTarget
import Definitions.hex_c9.hex_a0.Def_OAI_Analysis_Cotype_DampedPolynomial
import Definitions.hex_6d.hex_21.Def_OAI_Analysis_Cotype_GroupedPolynomial
import Definitions.hex_91.hex_88.Def_OAI_Analysis_Cotype_ProjectionCoefficients
import Definitions.hex_55.hex_ee.Def_OAI_Analysis_Cotype_PatternNormalization
import Definitions.hex_cd.hex_fd.Def_OAI_Analysis_Cotype_PatternProjections
import Definitions.hex_2f.hex_54.Def_OAI_Analysis_Cotype_DeletedTail
import Definitions.hex_3b.hex_f7.Def_OAI_Analysis_Cotype_ChebyshevBounds
import Definitions.hex_06.hex_0a.Def_OAI_Analysis_Cotype_ChebyshevTruncation
import Definitions.hex_6e.hex_6c.Def_OAI_Analysis_Cotype_BivariateSplit

open OAI OAI.Cotype
open scoped BigOperators
open Polynomial Polynomial.Chebyshev
variable {m : ℕ}
theorem h50x_cheb (Q : ℝ[X]) (d : ℕ) (hdeg : Q.degree ≤ d) :
    ∃ c : Fin (d+1) → ℝ, ∑ j, c j • T ℝ (j : ℕ) = Q := by
  have hQ : Q ∈ degreeLE ℝ d := mem_degreeLE.mpr hdeg
  rw [← Sequence.span_degreeLE (chebyshevTsequence ℝ) (fun i _ => by simp)] at hQ
  have himg : (chebyshevTsequence ℝ) '' Set.Iic d = Set.range (fun j : Fin (d+1) => T ℝ (j : ℕ)) := by
    ext p; simp only [Set.mem_image, Set.mem_Iic, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, by simp [chebyshevTsequence]⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, by omega, by simp [chebyshevTsequence]⟩
  rw [himg] at hQ
  exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp hQ

theorem h50x_low (d k : ℕ) (hk : k ≤ d) : chebLow d ((X : ℝ[X]) ^ k) = X ^ k := by
  obtain ⟨c, hc⟩ := h50x_cheb ((X : ℝ[X]) ^ k) k (by rw [degree_X_pow])
  rw [← hc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, chebLow_basis, if_pos (by omega)]

theorem solution (f : SignMatrix m → ℝ) (d : ℕ) (s : ℝ) :
    (splitHighU f d s).degree ≤ d := by
  rw [← mem_degreeLE]
  unfold splitHighU
  refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l ≤ d
  · exact Submodule.smul_mem _ _ (mem_degreeLE.mpr ((degree_X_pow_le l).trans (by exact_mod_cast hl)))
  · have hz : retainedCoefficient f d k l * (((X : ℝ[X]) ^ k - chebLow d (X ^ k)).eval s) = 0 := by
      unfold retainedCoefficient
      by_cases hk : k ≤ d
      · rw [h50x_low d k hk, sub_self, eval_zero, mul_zero]
      · rw [if_neg (by omega), zero_mul]
    rw [hz, zero_smul]
    exact Submodule.zero_mem _

