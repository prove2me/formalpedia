-- Prove2me | solution 1 for GlobalTheory.casKLe_subspace_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T07:23:31.722797+00:00
-- url     : https://prove2.me/submissions/662244ce-66e1-462d-bfee-c97302f8bb51

import Mathlib
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_17.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CasKIsSymmetricAndFormStatement
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ReInnerLeOnImageOfIntertwiningStatement
import Definitions.hex_e0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CompactCasimirLeSubspaceMonotone
import Theorems.hex_02.hex_25.Thm_GlobalTheory_casK_mem_of_compact_stable
import Theorems.hex_2a.hex_fa.Thm_GlobalTheory_quadForm_le_on_sup
import Theorems.hex_7f.hex_ae.Thm_GlobalTheory_T_casK_isSymmetric_and_inner_re_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset BranchingSupport Formalism.REAL Formalism.QuantumDeterminants
open scoped InnerProductSpace
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℂ M] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M), KUnit ε E → (∀ c, CasKLe ε E c 0) ∧ (∀ c x y, CasKLe ε E c x → CasKLe ε E c y → CasKLe ε E c (x + y)) ∧ (∀ c (a : ℂ) x, CasKLe ε E c x → CasKLe ε E c (a • x)) ∧ ∀ c c' x, 0 ≤ c → c ≤ c' → CasKLe ε E c x → CasKLe ε E c' x := by
  intro M _ _ n ε E hU
  refine ⟨fun c => ⟨⊥, inferInstance, ?_, Submodule.zero_mem _, ?_⟩, ?_, ?_, ?_⟩
  · intro a b _ x hx
    rw [Submodule.mem_bot] at hx
    simp [hx]
  · intro x hx
    rw [Submodule.mem_bot] at hx
    simp [hx]
  · rintro c x y ⟨S₁, f₁, s₁, hx, b₁⟩ ⟨S₂, f₂, s₂, hy, b₂⟩
    refine ⟨S₁ ⊔ S₂, inferInstance, ?_, Submodule.add_mem_sup hx hy, ?_⟩
    · intro a b hab w hw
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add]
      exact Submodule.add_mem_sup (s₁ a b hab u hu) (s₂ a b hab v hv)
    · exact quadForm_le_on_sup _ (GlobalTheory.T.casK_isSymmetric_and_inner_re_eq M n ε E hU).1 _ S₁ S₂
        (casK_mem_of_compact_stable ε E S₁ s₁) (casK_mem_of_compact_stable ε E S₂ s₂) b₁ b₂
  · rintro c a x ⟨S, f, s, hx, b⟩
    exact ⟨S, f, s, S.smul_mem a hx, b⟩
  · rintro c c' x hc hcc ⟨S, f, s, hx, b⟩
    refine ⟨S, f, s, hx, fun y hy => (b y hy).trans ?_⟩
    gcongr
end GlobalTheory
