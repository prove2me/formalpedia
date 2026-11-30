-- Prove2me | solution 1 for GlobalTheory.QCoh.isLocalizedModule_of_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T18:06:22.547906+00:00
-- url     : https://prove2.me/submissions/5f72179f-3d87-4ab1-b5da-f1f41ef77922

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_6a.hex_00.Thm_GlobalTheory_QCoh_isUnit_res_of_le_basicOpen
import Theorems.hex_e3.hex_7b.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_res
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} (F : X.Modules) {U V W : X.Opens}
variable [F.IsQuasicoherent]
namespace GlobalTheory.QCoh
theorem _root_.solution (hU : IsAffineOpen U) {A : Type*} [CommRing A]
    (φ : A →+* Γ(X, U)) (a : A) (h : V ≤ U) (hV : V = X.basicOpen (φ a))
    [Module A Γ(F, U)] [Module A Γ(F, V)]
    (hsU : ∀ (r : A) (s : Γ(F, U)), r • s = φ r • s)
    (hsV : ∀ (r : A) (s : Γ(F, V)), r • s = X.presheaf.map (homOfLE h).op (φ r) • s)
    (l : Γ(F, U) →ₗ[A] Γ(F, V)) (hl : ∀ s, l s = F.presheaf.map (homOfLE h).op s) :
    IsLocalizedModule.Away a l := by
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun s ↦ ?_) (fun t ht ↦ ?_)
  · have := (isUnit_res_of_le_basicOpen (φ a) h hV.le).map
      (algebraMap Γ(X, V) (Module.End Γ(X, V) Γ(F, V)))
    rw [Module.End.isUnit_iff] at this ⊢
    convert this using 1
    ext s
    exact hsV a s
  · obtain ⟨n, t, ht⟩ := exists_pow_smul_eq_res F hU (φ a) h hV s
    exact ⟨n, t, by rw [hsV, hl, map_pow, map_pow, ht]⟩
  · obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero F hU (φ a) h hV t (by rw [← hl, ht])
    exact ⟨n, by rw [hsU, map_pow, hn]⟩
end GlobalTheory.QCoh
