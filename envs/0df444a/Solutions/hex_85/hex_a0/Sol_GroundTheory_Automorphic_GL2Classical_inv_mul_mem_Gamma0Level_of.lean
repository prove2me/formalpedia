-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.inv_mul_mem_Gamma0Level_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:57:01.331281+00:00
-- url     : https://prove2.me/submissions/e90f1efd-ca30-4646-bb76-c7b893f90fbe

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Theorems.hex_eb.hex_9c.Thm_GroundTheory_Automorphic_GL2Classical_mem_Gamma0Level_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (ξ g : FiniteAdelicGL ℚ 2) (M : Matrix (Fin 2) (Fin 2) 𝔸f)
    (hM : (ξ : Matrix (Fin 2) (Fin 2) 𝔸f) * M = g)
    (hent : ∀ a b, M a b ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) (hc : M 1 0 ∈ levelIdeal N)
    (u : 𝔸fˣ) (hu : M.det = u) (hu' : (u⁻¹ : 𝔸fˣ).val ∈ integralFiniteAdeles (𝓞 ℚ) ℚ) :
    ξ⁻¹ * g ∈ Gamma0Level N := by
  have hval : ((ξ⁻¹ * g : FiniteAdelicGL ℚ 2) : Matrix (Fin 2) (Fin 2) 𝔸f) = M := by
    rw [Units.val_mul, ← hM, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  have hdet : Matrix.GeneralLinearGroup.det (ξ⁻¹ * g) = u := by
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, hval, hu]
  refine mem_Gamma0Level_of N (fun a b => ?_) ?_ ?_
  · rw [hval]; exact hent a b
  · rw [hdet]; exact hu'
  · rw [hval]; exact hc
end GroundTheory.Automorphic.GL2Classical
