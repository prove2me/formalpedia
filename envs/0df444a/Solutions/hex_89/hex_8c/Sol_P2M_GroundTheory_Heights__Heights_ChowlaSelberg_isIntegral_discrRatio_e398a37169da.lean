-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isIntegral_discrRatio_e398a37169da
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:08.009489+00:00
-- url     : https://prove2.me/submissions/7ebff51f-7613-45f5-8048-aeca2301e760

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
import Theorems.hex_e4.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_le_and_relIndex_ae22fb5183b3
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Global_Elliptic_exists_lattice_mul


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
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (hΔ : DeltaRatioIntegral.Statement)
    (hj : ∀ L : PeriodPair, latticeEnd L = cmRing σ → IsIntegral ℤ (weierstrassCurve L).j)
    (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔭 : (Ideal (𝓞 K))⁰)
    (hp : (Ideal.absNorm (𝔭 : Ideal (𝓞 K))).Prime) :
    IsIntegral ℤ (discrRatio σ L.lattice (FractionalIdeal.mk0 K 𝔭)) := by
  obtain ⟨L', hL', -⟩ := exists_lattice_mul σ hK L hL (FractionalIdeal.mk0 K 𝔭)
  obtain ⟨hle, hidx⟩ := le_and_relIndex σ hK L hL 𝔭 L' hL'
  have h := hΔ L L' _ hp hle hidx
  have : Algebra.IsIntegral ℤ (Algebra.adjoin ℤ {(weierstrassCurve L).j}) :=
    Algebra.IsIntegral.adjoin (by rintro x rfl; exact hj L hL)
  rw [discrRatio, ← hL']
  exact isIntegral_trans _ h
end GroundTheory.Heights₂.Heights.ChowlaSelberg
