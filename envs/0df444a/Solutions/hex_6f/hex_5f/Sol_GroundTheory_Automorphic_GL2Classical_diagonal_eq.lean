-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.diagonal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:11:22.027436+00:00
-- url     : https://prove2.me/submissions/db2d5366-c8e0-44ad-a6a6-a08d1d754b28

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Theorems.hex_d6.hex_d7.Thm_GroundTheory_Automorphic_GL2Classical_prodEquiv_realEmb
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (γ : GL (Fin 2) ℚ) :
    diagonal ℚ 2 γ = realEmb (toReal γ) * finEmb ℚ 2 (finiteDiagonal ℚ 2 γ) := by
  apply (prodEquiv ℚ 2).injective
  rw [map_mul, prodEquiv_realEmb, prodEquiv_finEmb, Prod.mk_mul_mk, mul_one, one_mul]
  refine Prod.ext (Units.ext (Matrix.ext fun a b => ?_)) (Units.ext (Matrix.ext fun a b => ?_))
  · change (algebraMap ℚ (InfiniteAdeleRing ℚ)) (γ a b) =
      RationalIdeles.realEquiv.symm (((γ : Matrix (Fin 2) (Fin 2) ℚ) a b : ℚ) : ℝ)
    exact RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (InfiniteAdeleRing ℚ))
      (RationalIdeles.realEquiv.symm.toRingHom.comp (Rat.castHom ℝ))) _
  · rfl
end GroundTheory.Automorphic.GL2Classical
