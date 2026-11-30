-- Prove2me | solution 1 for UpperTheory.V.mk_mem_ShaMinus_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:54.695955+00:00
-- url     : https://prove2.me/submissions/191a4569-da06-4dd4-bc5f-b881946980b7

import Definitions.hex_8e.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LengthEqAddEigen
import Definitions.hex_2a.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsSign
import Theorems.hex_40.hex_b0.Thm_UpperTheory_V_twScal_conj
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_49.hex_b0.Thm_UpperTheory_V_exists_cocycle_h1TwistConjByLift_mk_eq_mk
import Theorems.hex_01.hex_97.Thm_UpperTheory_V_galois_action_cohomology_eq_conj
import Theorems.hex_12.hex_65.Thm_UpperTheory_V_mk_eq_mk_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
namespace UpperTheory.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime]
variable [IsCMField E]
private theorem mem_eig (D : LData E Ω l) (e : ℕ) {σ : Ω ≃+* Ω} (h : IsConjOm σ) (z : Z1 (qzTw D (e : ℤ))) (s : ℤ_[l]) :
    (Submodule.Quotient.mk z : H1 (qzTw D (e : ℤ))) ∈ (cAct D e).eigenspace ((-1) ^ e * s) ↔
      ∃ m, ∀ g, z.1 (conjGS D h.isLift g) - s • z.1 g = qzTw D e g m - m := by
  obtain ⟨z₁, e₁, f₁⟩ := exists_cocycle_h1TwistConjByLift_mk_eq_mk D e h.isLift z
  have hs : (-1 : ℤ_[l]) ^ e * (-1) ^ e = 1 := by rw [← mul_pow]; simp
  rw [Module.End.mem_eigenspace_iff, cAct, galois_action_cohomology_eq_conj D e h.isLift, e₁, ← Submodule.Quotient.mk_smul]
  refine (mk_eq_mk_iff _ _ _).trans ?_
  have key : ∀ g, z₁.1 g - (((-1 : ℤ_[l]) ^ e * s) • z).1 g =
      (-1 : ℤ_[l]) ^ e • (z.1 (conjGS D h.isLift g) - s • z.1 g) := fun g => by
    rw [f₁, twScal_conj (E := E) h, smul_sub, smul_smul]; rfl
  simp only [key]
  refine ⟨fun ⟨m, hm⟩ => ⟨(-1 : ℤ_[l]) ^ e • m, fun g => ?_⟩, fun ⟨m, hm⟩ => ⟨(-1 : ℤ_[l]) ^ e • m, fun g => ?_⟩⟩
  · rw [map_smul, ← smul_sub, ← hm, smul_smul, hs, one_smul]
  · rw [map_smul, ← smul_sub, ← hm]
end UpperTheory.V
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open UpperTheory UpperTheory.V
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {l : ℕ} [Fact l.Prime]
variable [IsCMField E]
namespace UpperTheory.V
theorem _root_.solution (D : LData E Ω l) (e : ℕ) {σ : Ω ≃+* Ω} (h : IsConjOm σ) (z : Z1 (qzTw D (e : ℤ))) :
    Submodule.Quotient.mk z ∈ ShaMinus D e ↔ Submodule.Quotient.mk z ∈ Sha D e ∧
      ∃ m, ∀ g, z.1 (conjGS D h.isLift g) + z.1 g = qzTw D e g m - m := by
  have := mem_eig D e h z (-1)
  simp only [← pow_succ, neg_smul, one_smul, sub_neg_eq_add] at this
  exact and_congr_right fun _ => this
end UpperTheory.V
