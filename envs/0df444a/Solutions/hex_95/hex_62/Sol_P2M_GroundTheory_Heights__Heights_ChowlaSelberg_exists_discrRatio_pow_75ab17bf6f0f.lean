-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_exists_discrRatio_pow_75ab17bf6f0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:28.607172+00:00
-- url     : https://prove2.me/submissions/d269c063-81f0-43c1-b2bf-370f9d3223ad

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
import Theorems.hex_89.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isIntegral_discrRatio_e398a37169da
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Global_Elliptic_exists_lattice_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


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
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (σ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK
variable [Algebra.IsQuadraticExtension ℚ K] (S : PrimeDiscriminant K)
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (hW : WCocycle.Statement S) (hΔ : DeltaRatioIntegral.Statement)
    (hj : JIntegral.Statement S) (L : PeriodPair) (hL : latticeEnd L = cmRing σ)
    (𝔭 : (Ideal (𝓞 K))⁰) (hp : (Ideal.absNorm (𝔭 : Ideal (𝓞 K))).Prime) (n : ℕ) :
    ∃ c : ℂ, IsIntegral ℤ c ∧ discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔭 ^ (n + 1)) =
      discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔭) * c := by
  induction n with
  | zero => exact ⟨1, isIntegral_one, by rw [zero_add, pow_one, mul_one]⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨L', hL', hL'e⟩ := exists_lattice_mul σ hK L hL (FractionalIdeal.mk0 K 𝔭 ^ (n + 1))
    have hw := isIntegral_discrRatio σ hK hΔ (hj σ) L' hL'e 𝔭 hp
    refine ⟨c * discrRatio σ L'.lattice (FractionalIdeal.mk0 K 𝔭), hc.mul hw, ?_⟩
    rw [pow_succ, hW σ L hL, e, ← hL', mul_assoc]
end GroundTheory.Heights₂.Heights.ChowlaSelberg
