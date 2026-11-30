-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.rationalGL_le_normOneGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:01:17.907944+00:00
-- url     : https://prove2.me/submissions/a54ec177-76a3-4a28-b884-d0a300a9259c

import Mathlib
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_0b.hex_1b.Def_GroundTheory_AutomorphicForms_QuotientMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Theorems.hex_d9.hex_7d.Thm_GroundTheory_Automorphic_Reduction_mem_normOneGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution : AdelicGLn.rationalGL K n ≤ normOneGL K n := by
  rintro _ ⟨γ, rfl⟩
  have h : AdelicGLn.det K n (AdelicGLn.diagonal K n γ) =
      IdeleGroup.diagonal K (Matrix.GeneralLinearGroup.det γ) := by
    refine Units.ext ?_
    rw [AdelicGLn.coe_det, IdeleGroup.coe_diagonal]
    exact (RingHom.map_det (algebraMap K 𝔸[K]) (γ : Matrix (Fin n) (Fin n) K)).symm
  rw [mem_normOneGL, h, ideleModule_diagonal, Positive.val_one]
end GroundTheory.Automorphic.Reduction
