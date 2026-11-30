-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.exists_finiteDiagonal_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:18:47.613401+00:00
-- url     : https://prove2.me/submissions/bc03d0b6-fa22-4165-b848-854c630cfda3

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Theorems.hex_8b.hex_79.Thm_GroundTheory_Automorphic_AdelicGLn_mem_finiteSL
import Theorems.hex_c1.hex_62.Thm_GroundTheory_Automorphic_AdelicGLn_finiteSL_le_topologicalClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]
variable (n : ℕ)
variable {K n}
variable (K n)
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution {g : FiniteAdelicGL K n}
    (hg : Matrix.GeneralLinearGroup.det g = 1) {U : Set (FiniteAdelicGL K n)} (hU : U ∈ 𝓝 g) :
    ∃ γ : GL (Fin n) K, Matrix.GeneralLinearGroup.det γ = 1 ∧ finiteDiagonal K n γ ∈ U := by
  have h := finiteSL_le_topologicalClosure K n ((mem_finiteSL K n).2 hg)
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, mem_closure_iff_nhds] at h
  obtain ⟨_, hxU, γ, hγ, rfl⟩ := h U hU
  exact ⟨γ, MonoidHom.mem_ker.1 hγ, hxU⟩
end GroundTheory.Automorphic.AdelicGLn
