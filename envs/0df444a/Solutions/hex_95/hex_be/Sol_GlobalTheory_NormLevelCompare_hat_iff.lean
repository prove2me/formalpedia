-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.hat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:47:29.006134+00:00
-- url     : https://prove2.me/submissions/7be0ecee-75fe-47cc-934e-70cd7b43085b

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_44.hex_f8.Thm_GlobalTheory_NormLevelCompare_hat_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
include he
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℚ V] (L : Set V)
    (x : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic V) : tr e V x ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L ↔ x ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.hat L := by
  constructor
  · intro hx
    suffices H : ∀ t ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.hat L, (tr e V).symm t ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.hat L by
      simpa using H _ hx
    intro t ht
    induction ht using AddSubgroup.closure_induction with
    | mem t ht =>
      obtain ⟨z, hz, x, hx, rfl⟩ := ht
      obtain ⟨z, rfl⟩ := e.surjective z
      rw [← tr_tmul, LinearEquiv.symm_apply_apply]
      have h1 : (1 : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af) ⊗ₜ[ℚ] x ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.hat L :=
        Submodule.subset_span ⟨x, hx, rfl⟩
      have h2 := (IndefiniteRowSideFullHecke.IdeleNormTraceForm.hat L).smul_mem (⟨z, (he z).1 hz⟩ : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat) h1
      have h3 : (⟨z, (he z).1 hz⟩ : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat) • ((1 : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af) ⊗ₜ[ℚ] x) =
          z ⊗ₜ[ℚ] x := by
        change z • ((1 : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af) ⊗ₜ[ℚ] x) = _
        simp [smul_tmul']
      rwa [h3] at h2
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  · intro hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, hx, rfl⟩ := ht
      exact AddSubgroup.subset_closure ⟨1, one_mem _, x, hx, by simp⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul z x _ hx =>
      change tr e V ((z : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af) • x) ∈ _
      rw [tr_smul]
      exact hat_smul_mem L ((he _).2 z.2) hx
end GlobalTheory.NormLevelCompare
