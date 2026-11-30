-- Prove2me | solution 1 for UpperTheory.TNZ.P_indExt.expr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:27.08488+00:00
-- url     : https://prove2.me/submissions/511c606b-5472-4588-be64-8f07562aa489

import Definitions.hex_8c.hex_dd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_TensorProductVectors
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_cb.hex_77.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PIndExt
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open scoped TensorProduct Pointwise
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.P_indExt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n) {X : Fin G.s → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
  (σ : ∀ a, Representation ℂ (GL (Fin (G.d a)) k) (X a))
variable {G σ}
namespace UpperTheory.TNZ.P_indExt
theorem _root_.solution (hL : LeviSubgroupRestriction) (hP : ParabolicInductionKernel) {φ : ↥(KO k (Fin n)) → ℂ} (hφ : φ ∈ G.V0sp)
    {v : ⨂[ℂ] a, X a}
    (hv : ∀ m : Levi k (fun a => Fin (G.d a)), (∀ a, m a ∈ KO k (Fin (G.d a))) →
      piTensor σ m v = (∏ a, ((G.μ a (GeneralLinearGroup.det (m a)) : ℂˣ) : ℂ)) • v)
    (p p' : parab k G.e) (w w' : GL (Fin n) k) (hw : w ∈ KO k (Fin n)) (hw' : w' ∈ KO k (Fin n))
    (he : (p : GL (Fin n) k) * w = p' * w') :
    (deltaHalf k (fun a => Fin (G.d a)) (leviProj k G.e p') : ℂ) • piTensor σ (leviProj k G.e p') (φ ⟨w', hw'⟩ • v) =
      (deltaHalf k (fun a => Fin (G.d a)) (leviProj k G.e p) : ℂ) • piTensor σ (leviProj k G.e p) (φ ⟨w, hw⟩ • v) := by
  obtain ⟨hφ1, -⟩ := hφ
  obtain ⟨q, rfl⟩ : ∃ q : parab k G.e, p = p' * q := ⟨p'⁻¹ * p, (mul_inv_cancel_left p' p).symm⟩
  have hw'eq : w' = (q : GL (Fin n) k) * w := by
    rw [Subgroup.coe_mul, mul_assoc] at he
    exact (mul_left_cancel he).symm
  have hqK : (q : GL (Fin n) k) ∈ KO k (Fin n) := by
    have : (q : GL (Fin n) k) = w' * w⁻¹ := by rw [hw'eq, mul_inv_cancel_right]
    rw [this]
    exact mul_mem hw' (inv_mem hw)
  subst hw'eq
  have h1 : φ ⟨(q : GL (Fin n) k) * w, hw'⟩ = G.lam (q : GL (Fin n) k) * φ ⟨w, hw⟩ :=
    hφ1 ⟨q, hqK⟩ ⟨hqK, q.2⟩ ⟨w, hw⟩
  have hP' := hP k G.s n G.d G.hd q hqK
  have hδ : deltaHalf k (fun a => Fin (G.d a)) (leviProj k G.e q) = 1 := hP'.2
  have hρ : piTensor σ (leviProj k G.e q) v = G.lam (q : GL (Fin n) k) • v := by
    rw [hv _ hP'.1, hL k n G q hqK]
  rw [(leviProj k G.e).map_mul p' q, (deltaHalf k (fun a => Fin (G.d a))).map_mul, hδ, mul_one,
    (piTensor σ).map_mul, Module.End.mul_apply, map_smul (piTensor σ (leviProj k G.e q)), hρ, h1, smul_smul, mul_comm]
end UpperTheory.TNZ.P_indExt
