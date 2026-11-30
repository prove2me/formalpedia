-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.vPoly_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:46:57.561547+00:00
-- url     : https://prove2.me/submissions/acf1131f-77be-4a6c-80cc-9c5949a4f7f1

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {t : ℂ} (ht : Function.Injective fun k : ℕ => t ^ k) (m : ℕ) :
    vPoly m t ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun k _ => div_ne_zero ?_ ?_
  · intro h
    have h' : t ^ (k + 1) = t ^ 0 := by rw [pow_zero]; exact (sub_eq_zero.1 h).symm
    have := ht h'
    omega
  · intro h
    have h' : t ^ 1 = t ^ 0 := by rw [pow_zero, pow_one]; exact (sub_eq_zero.1 h).symm
    have := ht h'
    omega
end GroundTheory.Automorphic.Spherical
