-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.ip_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:29:26.269047+00:00
-- url     : https://prove2.me/submissions/8184bc67-3b0a-415d-ae2c-918ff13aa2a3

import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
  {ip : (X → ℂ) → (X → ℂ) → ℂ}
theorem _root_.solution (h : IsCCR Sm aP aM) (hs : IsSesq Sm ip) {β : Type} (S : Finset β) (c : β → ℂ)
    (f : β → X → ℂ) (hf : ∀ b ∈ S, f b ∈ Sm) {g : X → ℂ} (hg : g ∈ Sm) :
    ip (∑ b ∈ S, c b • f b) g = ∑ b ∈ S, c b * ip (f b) g  := by
  classical
  have h0 : ip 0 g = 0 := by
    have := (hs 0 0 g (1 : ℂ) h.zero_mem h.zero_mem hg).1
    rw [one_smul, one_mul, add_zero] at this
    exact left_eq_add.mp this
  have key : (∑ b ∈ S, c b • f b) ∈ Sm ∧ ip (∑ b ∈ S, c b • f b) g = ∑ b ∈ S, c b * ip (f b) g := by
    induction S using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨h.zero_mem, h0⟩
    | insert a s ha ih =>
      obtain ⟨hm, he⟩ := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      have hfa := hf a (Finset.mem_insert_self _ _)
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (c a • f a)]
      refine ⟨h.add_mem _ _ hm (h.smul_mem _ _ hfa), ?_⟩
      rw [(hs _ _ g (c a) hm hfa hg).1, he, add_comm]
  exact key.2

