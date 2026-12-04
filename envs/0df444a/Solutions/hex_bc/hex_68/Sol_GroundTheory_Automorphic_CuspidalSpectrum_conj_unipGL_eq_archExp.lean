-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.conj_unipGL_eq_archExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:00.363724+00:00
-- url     : https://prove2.me/submissions/fbd07cc5-76d1-44a2-ad33-4c7c2d6ebe87

import Mathlib
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_f1.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusReduction
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Theorems.hex_01.hex_27.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_conj_unipGL
import Theorems.hex_41.hex_48.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_expG_top
import Theorems.hex_54.hex_f6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_conjArch_mul_conjArch
import Theorems.hex_4e.hex_be.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exp_eq_one_add_of_mul_self_eq_zero
import Theorems.hex_56.hex_7e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_prodEquiv_conj_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {r : ℕ} (x : AdelicGLn.AdelicGL K n) (P : UPos n r → 𝔸[K])
    (hP : ∀ p, (P p).2 = 0) : x⁻¹ * unipGL P * x = archExp (conjArch K n x P) := by
  set g := x⁻¹ * unipGL P * x with hg
  have hfin : finPart g = 1 := prodEquiv_conj_snd x P hP
  rw [← infEmb_archPart_mul_finEmb_finPart g, hfin, map_one, mul_one, archExp]
  congr 1
  refine Subtype.ext (Units.ext ?_)
  rw [coe_expG_top, exp_eq_one_add_of_mul_self_eq_zero (conjArch_mul_conjArch x P P)]
  show archMat K n ((g : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) = _
  rw [hg, coe_conj_unipGL, map_add, map_one]
  rfl
end GroundTheory.Automorphic.CuspidalSpectrum
