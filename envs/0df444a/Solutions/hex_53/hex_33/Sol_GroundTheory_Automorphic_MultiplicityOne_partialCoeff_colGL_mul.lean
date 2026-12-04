-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.partialCoeff_colGL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:51:41.104479+00:00
-- url     : https://prove2.me/submissions/4e2c9d1d-69a7-4065-873d-98d8f66e5a45

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
import Theorems.hex_a4.hex_b2.Thm_GroundTheory_Automorphic_MultiplicityOne_colGL_mul_colGL_of_lt
import Theorems.hex_f9.hex_ee.Thm_GroundTheory_Automorphic_MultiplicityOne_pair_lastVec_colShift
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_25.hex_79.Thm_GroundTheory_Automorphic_FourierWhittaker_colGL_add
import Theorems.hex_33.hex_f1.Thm_GroundTheory_Automorphic_FourierWhittaker_diagonal_colGL
import Theorems.hex_e7.hex_06.Thm_GroundTheory_Automorphic_FourierWhittaker_mem_vecLattice
import Theorems.hex_ec.hex_70.Thm_GroundTheory_Automorphic_FourierWhittaker_pair_add
import Theorems.hex_b8.hex_8a.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_of_lt
import Theorems.hex_ed.hex_93.Thm_GroundTheory_Automorphic_FourierWhittaker_partialCoeff_succ_diagonal_colGL
import Theorems.hex_cc.hex_a9.Thm_GroundTheory_Automorphic_FourierWhittaker_vecCoeff_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hl : IsLeftInvariant ϕ) :
    ∀ (m k : ℕ), n - k = m → ∀ j, k ≤ j → j < n → ∀ (y : Fin j → 𝔸[K]) (g : AdelicGLn.AdelicGL K n),
      partialCoeff ϕ k (colGL j y * g) =
        (GroundTheory.Global.adelicChar K (pair (lastVec j) y) : ℂ) * partialCoeff ϕ k g := by
  intro m
  induction m with
  | zero => intro k hk j hkj hj; omega
  | succ m ih =>
    intro k hkm j hkj hj y g
    have hk : k < n := by omega
    rw [partialCoeff_of_lt ϕ hk, stepCoeff, stepCoeff]
    have hper : ∀ g', ∀ ξ ∈ vecLattice K (Fin k), ∀ x,
        partialCoeff ϕ (k + 1) (colGL k (ξ + x) * g') = partialCoeff ϕ (k + 1) (colGL k x * g') := by
      intro g' ξ hξ x
      obtain ⟨η, rfl⟩ := mem_vecLattice.1 hξ
      rw [colGL_add, mul_assoc, ← diagonal_colGL, partialCoeff_succ_diagonal_colGL hl hk]
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · have e : (fun x : Fin k → 𝔸[K] => partialCoeff ϕ (k + 1) (colGL k x * (colGL k y * g))) =
          fun x => partialCoeff ϕ (k + 1) (colGL k (x + y) * g) := by
        funext x
        rw [colGL_add, mul_assoc]
      rw [e]
      exact vecCoeff_translate (f := fun x => partialCoeff ϕ (k + 1) (colGL k x * g)) (hper g) y
        (lastVec k)
    · have e : (fun x : Fin k → 𝔸[K] => partialCoeff ϕ (k + 1) (colGL k x * (colGL j y * g))) =
          fun x => (GroundTheory.Global.adelicChar K (pair (lastVec j) y) : ℂ) *
            partialCoeff ϕ (k + 1) (colGL k x * g) := by
        funext x
        rw [← mul_assoc, colGL_mul_colGL_of_lt hlt, mul_assoc,
          ih (k + 1) (by omega) j hlt hj, FourierWhittaker.pair_add, pair_lastVec_colShift, add_zero]
      rw [e]
      unfold vecCoeff
      simp_rw [mul_assoc]
      rw [integral_const_mul]
end GroundTheory.Automorphic.MultiplicityOne
