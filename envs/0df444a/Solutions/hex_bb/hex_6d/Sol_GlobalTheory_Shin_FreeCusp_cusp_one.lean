-- Prove2me | solution 1 for GlobalTheory.Shin.FreeCusp.cusp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:14.038241+00:00
-- url     : https://prove2.me/submissions/8de45736-648e-4af0-b56c-59189a1a4c77

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesCuspidalCharacterGLFin
import Theorems.hex_b7.hex_dd.Thm_GlobalTheory_Shin_FreeCusp_charpoly_one
import Theorems.hex_9c.hex_7f.Thm_GlobalTheory_Shin_FreeCusp_rootSum_X_sub_C
import Theorems.hex_1e.hex_c1.Thm_GlobalTheory_CuspGL_PsiPrimitive_psi_trivial
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_CuspGL_psi_eq
import Theorems.hex_07.hex_e7.Thm_GlobalTheory_CuspGL_rootSum_isAdditive_and_pow_X_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FreeCusp
namespace GlobalTheory.Shin.FreeCusp
theorem _root_.solution {F : Type} [Field F] (θ : AlgebraicClosure F →* ℂ) (k : ℕ) (x : GL (Fin 1) F) :
    cusp θ 1 k x = θ (algebraMap F (AlgebraicClosure F) ((x : Matrix (Fin 1) (Fin 1) F) 0 0)) ^ k := by
  have hs := (rootSum_isAdditive_and_pow_X_sub_one F θ k).1
  unfold cusp psiG
  rw [psi_eq]
  have hz : ∑ᶠ W : {W : Submodule F (Fin 1 → F) // W ≠ ⊤ ∧ ∀ v ∈ W,
      Matrix.toLin' (x : Matrix (Fin 1) (Fin 1) F) v ∈ W},
      psi (rootSum θ k) W.1 ((Matrix.toLin' (x : Matrix (Fin 1) (Fin 1) F)).restrict W.2.2) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
    have h1 := Submodule.finrank_lt W.2.1
    rw [Module.finrank_fin_fun] at h1
    haveI : Subsingleton W.1 := (Module.finrank_zero_iff (R := F)).mp (by omega)
    exact PsiPrimitive.psi_trivial _ hs _ _
  rw [hz, sub_zero, Matrix.charpoly_toLin', charpoly_one, rootSum_X_sub_C]
  simp
end GlobalTheory.Shin.FreeCusp
