-- Prove2me | solution 1 for GlobalTheory.LangWitt.exists_frob_eq_mul_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:08.754205+00:00
-- url     : https://prove2.me/submissions/94360e76-aa2c-4087-92b4-f87bb954ad60

import Mathlib
import Definitions.hex_be.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ColMeas
import Definitions.hex_83.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LangXRoot
import Definitions.hex_6c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFrobEqMulField
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_PMonE_LangIsogenyConstruction_lang_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.LangWitt
open Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
namespace GlobalTheory.LangWitt
theorem _root_.solution {d : ℕ} (N : Matrix (Fin d) (Fin d) k) (hN : IsUnit N.det) :
    ∃ V : Matrix (Fin d) (Fin d) k, IsUnit V.det ∧ V.map (frobenius k p) = N * V := by
  classical
  let fr : (Fin d → k) →+ (Fin d → k) :=
    { toFun := fun v i => frobenius k p (v i)
      map_zero' := by ext; simp
      map_add' := fun v w => by ext; simp }
  let F : (Fin d → k) →+ (Fin d → k) := (Matrix.mulVecLin N⁻¹).toAddMonoidHom.comp fr
  have hFv : ∀ v, F v = N⁻¹ *ᵥ (fun i => frobenius k p (v i)) := fun v => rfl
  have hF : ∀ (a : k) (v : Fin d → k), F (a • v) = a ^ p • F v := by
    intro a v
    rw [hFv, hFv, ← Matrix.mulVec_smul]
    congr 1
    ext i
    simp [frobenius_def, mul_pow]
  have hinj : Function.Injective F := by
    intro v w h
    rw [hFv, hFv] at h
    have h2 := congrArg (N *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hN, Matrix.one_mulVec] at h2
    funext i
    exact (frobenius_inj k p) (congrFun h2 i)
  obtain ⟨b, hb⟩ := GlobalTheory.PMonE.LangIsogenyConstruction.lang_basis p hp.out.one_lt F hF hinj
  let b' := b.reindex (finCongr (Module.finrank_fin_fun k))
  have hb' : ∀ j, F (b' j) = b' j := fun j => by simp [b', hb]
  refine ⟨(Pi.basisFun k (Fin d)).toMatrix b', ?_, ?_⟩
  · have := (Pi.basisFun k (Fin d)).invertibleToMatrix b'
    exact isUnit_det_of_invertible _
  · ext i j
    have h2 := congrArg (N *ᵥ ·) (hb' j)
    simp only [hFv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hN, Matrix.one_mulVec] at h2
    have h3 := congrFun h2 i
    simp only [Matrix.map_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Matrix.mul_apply]
    rw [h3]
    simp [Matrix.mulVec, dotProduct]
end GlobalTheory.LangWitt
