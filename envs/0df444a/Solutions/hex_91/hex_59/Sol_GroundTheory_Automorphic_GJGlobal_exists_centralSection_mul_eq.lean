-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_centralSection_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:22:11.539231+00:00
-- url     : https://prove2.me/submissions/b7da20e0-9425-4d10-9e87-e0085ed474a2

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Theorems.hex_05.hex_f8.Thm_GroundTheory_Automorphic_GJGlobal_centralScale_pos
import Theorems.hex_fa.hex_9a.Thm_GroundTheory_Automorphic_Reduction_norm_posIdele_infinite
import Theorems.hex_ee.hex_2b.Thm_GroundTheory_Automorphic_Reduction_posIdele_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (t : {r : ℝ // 0 < r}) :
    ∃ a : 𝔸[K], (∀ w, ‖a.1 w‖ = centralScale (K := K) n t) ∧ a.2 = 1 ∧
      ∀ X : Matrix (Fin n) (Fin n) 𝔸[K],
        ((Reduction.centralSection K n t : AdelicGLn.AdelicGL K n) :
          Matrix (Fin n) (Fin n) 𝔸[K]) * X = a • X := by
  set a : 𝔸[K] := ((Reduction.posIdele (centralScale (K := K) n t) (centralScale_pos n t) :
    IdeleGroup K) : 𝔸[K]) with ha
  refine ⟨a, fun w => Reduction.norm_posIdele_infinite _ _ w, ?_, fun X => ?_⟩
  · ext v
    have h := Reduction.posIdele_finite (K := K) (centralScale (K := K) n t)
      (centralScale_pos (K := K) n t) v
    rw [ha, h]
    rfl
  · rw [Matrix.smul_eq_diagonal_mul]
    rfl
end GroundTheory.Automorphic.GJGlobal
