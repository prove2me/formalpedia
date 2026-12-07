-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_discrRatio_span_singleton_0678c7492e5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:56.499053+00:00
-- url     : https://prove2.me/submissions/dde4a5e0-98a3-46ce-8c63-2560f3f01ca9

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_37.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrincipal
import Theorems.hex_63.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_latticeDiscr_scale_of_ne_zero_1c84721747e8
import Theorems.hex_46.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_idealLattice_spanSingleton_mul_f28edf1a8a6e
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
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution (σ : K →+* ℂ) (L : PeriodPair) (hL : latticeEnd L = cmRing σ)
    (a : 𝓞 K) (ha : a ≠ 0) :
    discrRatio σ L.lattice (FractionalIdeal.mk0 K (spanNZ a ha)) = σ (algebraMap (𝓞 K) K a) ^ 12 := by
  have haK : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).2 ha
  have hσ : σ (algebraMap (𝓞 K) K a) ≠ 0 := (map_ne_zero σ).2 haK
  rw [discrRatio, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0, spanNZ,
    FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
    idealLattice_spanSingleton_mul σ L hL, latticeDiscr_scale_of_ne_zero _ ((map_ne_zero σ).2 (inv_ne_zero haK)),
    map_inv₀, inv_pow, inv_inv, latticeDiscr_lattice, mul_div_assoc, div_self (discr_ne_zero L), mul_one]
end GroundTheory.Heights₂.Heights.ChowlaSelberg
