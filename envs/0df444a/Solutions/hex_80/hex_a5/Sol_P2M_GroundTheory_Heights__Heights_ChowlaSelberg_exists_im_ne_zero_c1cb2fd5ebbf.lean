-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_im_ne_zero_c1cb2fd5ebbf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:37.682481+00:00
-- url     : https://prove2.me/submissions/f04a8afc-884f-4431-a6d8-a4663cacd570

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_7b.hex_43.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_DedekindZetaEqSumRealEisenstein
import Definitions.hex_4f.hex_c4.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassPeriodInvConj
import Definitions.hex_27.hex_71.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmClassReducedParamsNonemptyPf
import Definitions.hex_03.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PClassEpstein

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global GroundTheory.Global.Elliptic
open scoped nonZeroDivisors Real UpperHalfPlane
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
    (σ : K →+* ℂ) : ∃ x : K, (σ x).im ≠ 0 := by
  by_contra h
  push Not at h
  have hreal : (InfinitePlace.mk σ).IsReal := by
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact Complex.conj_eq_iff_im.mpr (h x)
  have h1 : 0 < InfinitePlace.nrRealPlaces K := by
    classical
    exact Fintype.card_pos_iff.mpr ⟨⟨_, hreal⟩⟩
  have h2 := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [Algebra.IsQuadraticExtension.finrank_eq_two] at h2
  have h3 : InfinitePlace.nrComplexPlaces K = 0 := by omega
  have h4 := sign_discr K
  rw [h3, pow_zero, S.discr_eq] at h4
  have hd := S.prime.pos
  have : (-(S.d : ℤ)).sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
  rw [this] at h4
  exact absurd h4 (by decide)
end GroundTheory.Heights₂.Heights.ChowlaSelberg
