-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.iwasawaExponent_normalGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:53:13.10162+00:00
-- url     : https://prove2.me/submissions/a8f8335a-9eb1-4fd0-8a67-f533f2e4ef68

import Mathlib
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_ec.hex_86.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedDegree
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Theorems.hex_4d.hex_43.Thm_GroundTheory_Automorphic_Spherical_normalGL_mem_borel
import Theorems.hex_31.hex_7f.Thm_GroundTheory_Automorphic_Iwasawa_coe_torusPow
import Theorems.hex_58.hex_a1.Thm_GroundTheory_Automorphic_Iwasawa_iwasawaExponent_eq
import Theorems.hex_80.hex_3e.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent
import Theorems.hex_96.hex_59.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_mem_borel
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "ϖ" => (GLnLocal.uniformizer F : F)
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (l : Fin n → ℕ) (c : NormalData F l) :
    iwasawaExponent F n (normalGL F l c) = fun i => (l i : ℤ) := by
  set L : Fin n → ℤ := fun i => (l i : ℤ)
  set u := normalGL F l c * torusPow F n (-L) with hu
  have huN : u ∈ unipotent F n := by
    refine (mem_unipotent F n).2 ⟨(Iwasawa.borel F n).mul_mem (normalGL_mem_borel l c)
      (torusPow_mem_borel F n _), fun i => ?_⟩
    rw [hu, mul_apply_self_of_mem_borel F n (normalGL_mem_borel l c) (torusPow_mem_borel F n _)]
    rw [coe_normalGL, normalMat_self, coe_torusPow, diagonal_apply_eq, Pi.neg_apply, ← zpow_natCast,
      ← zpow_add₀ (Cartan.uniformizer_ne_zero F), add_neg_cancel, zpow_zero]
  have : normalGL F l c = u * torusPow F n L * 1 := by
    rw [mul_one, hu, torusPow_neg, inv_mul_cancel_right]
  rw [this]
  exact iwasawaExponent_eq F n huN (integralGL F n).one_mem
end GroundTheory.Automorphic.Spherical
