-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.conj_blockEntry_apply_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:04.637376+00:00
-- url     : https://prove2.me/submissions/d4abcf35-991c-40ab-946f-7b0fddbb238c

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Theorems.hex_d6.hex_e3.Thm_GroundTheory_Automorphic_Reduction_mem_adelicBorel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {r : ℕ} {b : AdelicGLn.AdelicGL K n} (hb : b ∈ adelicBorel)
    (P : UPos n r → 𝔸[K]) {i j : Fin n} (hij : ¬ ((i : ℕ) < r ∧ r ≤ (j : ℕ))) :
    (((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * blockEntry P *
      (b : Matrix (Fin n) (Fin n) 𝔸[K])) i j = 0 := by
  have hb' : ((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]).IsUpperTriangular :=
    mem_adelicBorel.1 (inv_mem hb)
  have hb1 : (b : Matrix (Fin n) (Fin n) 𝔸[K]).IsUpperTriangular := mem_adelicBorel.1 hb
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hmj : j < m
  · rw [hb1 hmj, mul_zero]
  by_cases hli : l < i
  · rw [hb' hli, zero_mul, zero_mul]
  rw [blockEntry_apply, dif_neg, mul_zero, zero_mul]
  intro h
  apply hij
  have h1 : (i : ℕ) ≤ l := not_lt.1 hli
  have h2 : (m : ℕ) ≤ j := not_lt.1 hmj
  exact ⟨lt_of_le_of_lt h1 h.1, le_trans h.2 h2⟩
end GroundTheory.Automorphic.CuspidalSpectrum
