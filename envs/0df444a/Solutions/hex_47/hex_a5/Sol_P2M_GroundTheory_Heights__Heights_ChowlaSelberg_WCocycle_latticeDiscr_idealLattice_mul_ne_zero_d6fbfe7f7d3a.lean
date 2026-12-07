-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_latticeDiscr_idealLattice_mul_ne_zero_d6fbfe7f7d3a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:24.262477+00:00
-- url     : https://prove2.me/submissions/febff2a9-4dd9-4ec6-a680-50a02299d591

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_df.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PeriodLatticeIdeal
import Definitions.hex_79.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_WCocycleFull
import Theorems.hex_4b.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_latticeDiscr_scaleLattice_1a2d93599951
import Theorems.hex_b9.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_WCocycle_mul_scaleLattice_6689e5350d35
import Theorems.hex_fb.hex_80.Thm_GroundTheory_Global_Elliptic_exists_idealLattice_of_latticeEnd_eq
import Theorems.hex_56.hex_c3.Thm_GroundTheory_Global_Elliptic_idealLattice_mul
import Theorems.hex_1b.hex_c7.Thm_GroundTheory_Global_Elliptic_lattice_idealPeriodPair
import Theorems.hex_c2.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_PrimeDiscriminant_isTotallyComplex_9795ac84bba5
import Theorems.hex_50.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_lattice_cf9e27fa7b82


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
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open GroundTheory.Heights₂.Heights.ChowlaSelberg.WCocycle
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg.WCocycle
theorem _root_.solution (S : PrimeDiscriminant K) (σ : K →+* ℂ)
    (L : PeriodPair) (hL : latticeEnd L = cmRing σ) (𝔟 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    latticeDiscr (idealLattice σ ↑𝔟 * L.lattice) ≠ 0 := by
  have := S.isTotallyComplex
  have hK := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  obtain ⟨I, c, hc, hLI⟩ := exists_idealLattice_of_latticeEnd_eq σ hK L hL
  have hLc : L.lattice = scaleLattice c (idealLattice σ ↑I) := by
    apply SetLike.coe_injective
    rw [hLI, scaleLattice, Submodule.map_coe]
    rfl
  rw [hLc, mul_scaleLattice, latticeDiscr_scaleLattice hc, ← idealLattice_mul, ← Units.val_mul,
    ← lattice_idealPeriodPair σ hK, latticeDiscr_lattice]
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ hc)) (discr_ne_zero _)
end GroundTheory.Heights₂.Heights.ChowlaSelberg.WCocycle
