-- Prove2me | solution 1 for GlobalTheory.JacStages.piTensor_flatHom_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T19:43:50.992802+00:00
-- url     : https://prove2.me/submissions/582e6d61-f12a-4d09-a3c0-bc8720e81ebc

import Mathlib
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Theorems.hex_79.hex_65.Thm_GlobalTheory_JacStages_sigmaCurry_tprod
import Theorems.hex_0f.hex_3a.Thm_GlobalTheory_JacStages_flatTensorEquiv_reindex_tprod
import Theorems.hex_70.hex_be.Thm_GlobalTheory_JacStages_flatTensorEquiv_tprod
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.JacStages.sigmaCurry_tprod

set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacStages
noncomputable section
open PiTensorProduct Module
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacStages
variable {s : ℕ} {t : Fin s → ℕ}
namespace GlobalTheory.JacStages
theorem _root_.solution : ∀ (s : ℕ) (t : Fin s → ℕ) (Γ : ∀ a, Fin (t a) → Type) [∀ a b, Group (Γ a b)]
    (Y : ∀ a, Fin (t a) → Type) [∀ a b, AddCommGroup (Y a b)] [∀ a b, Module ℂ (Y a b)]
    (ρ : ∀ a b, Representation ℂ (Γ a b) (Y a b)),
    Nonempty (Representation.Equiv ((piTensor fun c : Fin (∑ a, t a) =>
        ρ (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2).comp (flatHom Γ))
      (piTensor fun a => piTensor (ρ a))) := by
  intro s t Γ _ Y _ _ ρ
  refine ⟨Representation.Equiv.mk (flatTensorEquiv Y) fun g => ?_⟩
  have key : ∀ w : ⨂[ℂ] p : Σ a, Fin (t a), Y p.1 p.2,
      flatTensorEquiv Y (((piTensor fun c : Fin (∑ a, t a) =>
        ρ (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2).comp (flatHom Γ)) g
          (reindex ℂ (fun p : Σ a, Fin (t a) => Y p.1 p.2) finSigmaFinEquiv w)) =
        piTensor (fun a => piTensor (ρ a)) g
          (flatTensorEquiv Y (reindex ℂ (fun p : Σ a, Fin (t a) => Y p.1 p.2) finSigmaFinEquiv w)) := by
    intro w
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      simp only [map_smul]
      congr 1
      rw [flatTensorEquiv_reindex_tprod, piTensor_tprod]
      simp only [piTensor_tprod]
      rw [reindex_tprod, MonoidHom.comp_apply, piTensor_tprod]
      exact flatTensorEquiv_tprod Y fun p => ρ p.1 p.2 (g p.1 p.2) (x p)
    | add w w' hw hw' =>
      simp only [map_add]
      rw [hw, hw']
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := (reindex ℂ (fun p : Σ a, Fin (t a) => Y p.1 p.2) finSigmaFinEquiv).surjective v
  exact key w
end GlobalTheory.JacStages
