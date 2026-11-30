-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.norm_vecCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:08:55.082806+00:00
-- url     : https://prove2.me/submissions/338dd920-e2fd-42ea-9aa6-37b47fe8d2a0

import Mathlib
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_13.hex_f1.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Series
import Theorems.hex_1b.hex_aa.Thm_GroundTheory_Automorphic_FourierWhittaker_vecMeasure_vecDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing FourierTransform
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {f : (ι → 𝔸[K]) → ℂ} {C : ℝ} (hC : ∀ x ∈ vecDomain K ι, ‖f x‖ ≤ C)
    (ξ : ι → K) : ‖vecCoeff f ξ‖ ≤ C := by
  have hμ : vecMeasure K ι (vecDomain K ι) < ⊤ := by rw [vecMeasure_vecDomain]; exact ENNReal.one_lt_top
  have := norm_setIntegral_le_of_norm_le_const (f := fun x =>
    f x * (GroundTheory.Global.adelicChar K (-pair ξ x) : ℂ)) hμ (C := C) fun x hx => by
      rw [norm_mul, Circle.norm_coe, mul_one]; exact hC x hx
  rwa [measureReal_def, vecMeasure_vecDomain, ENNReal.toReal_one, mul_one] at this
end GroundTheory.Automorphic.FourierWhittaker
