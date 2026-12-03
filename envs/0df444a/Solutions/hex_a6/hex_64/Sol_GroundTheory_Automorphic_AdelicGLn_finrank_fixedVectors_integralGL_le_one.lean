-- Prove2me | solution 1 for GroundTheory.Automorphic.AdelicGLn.finrank_fixedVectors_integralGL_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:02:17.112329+00:00
-- url     : https://prove2.me/submissions/7f731b4e-4bd8-4fe9-96c3-919accf67ac9

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Definitions.hex_1d.hex_c8.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Existence
import Definitions.hex_cf.hex_61.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Uniqueness
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Theorems.hex_c5.hex_a4.Thm_GroundTheory_Automorphic_Spherical_finrank_fixedVectors_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open Filter Function Module Set NumberField IsDedekindDomain
open scoped _root_.RestrictedProduct
open GroundTheory.Automorphic.AdelicGLn
open RestrictedTensor
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
namespace GroundTheory.Automorphic.AdelicGLn
theorem _root_.solution {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {W : Type*} [AddCommGroup W]
    [Module ℂ W] {σ : Representation ℂ (GL (Fin n) F) W} (hσ : IsSmooth σ)
    (hirr : σ.IsIrreducible) :
    Module.finrank ℂ (fixedVectors σ (GLnLocal.integralGL F n)) ≤ 1 := by
  by_cases h : fixedVectors σ (GLnLocal.integralGL F n) = ⊥
  · rw [h, finrank_bot]
    exact zero_le_one
  · haveI := hirr
    exact (Spherical.finrank_fixedVectors_eq_one hσ h).le
end GroundTheory.Automorphic.AdelicGLn
