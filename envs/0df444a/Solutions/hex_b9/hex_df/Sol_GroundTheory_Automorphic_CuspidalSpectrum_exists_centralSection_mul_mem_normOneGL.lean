-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.exists_centralSection_mul_mem_normOneGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:11:57.617757+00:00
-- url     : https://prove2.me/submissions/a05619ad-2826-4e4a-a518-47479909ab9d

import Mathlib
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (x : AdelicGLn.AdelicGL K n) :
    ∃ (s : {r : ℝ // 0 < r}) (y : AdelicGLn.AdelicGL K n), y ∈ Reduction.normOneGL K n ∧
      x = Reduction.centralSection K n s * y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, x, ?_, by rw [map_one, one_mul]⟩
    rw [Reduction.mem_normOneGL_iff_detModule]
    have : AdelicGLn.det K 0 x = 1 := Units.ext (by rw [AdelicGLn.coe_det, Matrix.det_isEmpty]; rfl)
    rw [Reduction.detModule, MonoidHom.comp_apply, this, map_one]
  · set s := Reduction.detModule K n x
    refine ⟨s, (Reduction.centralSection K n s)⁻¹ * x, ?_, by rw [mul_inv_cancel_left]⟩
    rw [Reduction.mem_normOneGL_iff_detModule, map_mul, map_inv,
      Reduction.detModule_centralSection hn, inv_mul_cancel]
end GroundTheory.Automorphic.CuspidalSpectrum
