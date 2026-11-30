-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CentralDom.exists_central_strictlyDominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:54:52.668031+00:00
-- url     : https://prove2.me/submissions/021503c2-d2ae-46b6-8f83-1a2d116fc816

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_53.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPowTendstoZero
import Definitions.hex_7d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExists
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_CompanionTheory_CentralDom_diagPow_neg
import Theorems.hex_18.hex_1b.Thm_GlobalTheory_CompanionTheory_CentralDom_diagPow_pow
import Theorems.hex_b9.hex_8b.Thm_GlobalTheory_CompanionTheory_CentralDom_exists_contract
import Theorems.hex_29.hex_20.Thm_GlobalTheory_CompanionTheory_CentralDom_zLevi_comm
import Theorems.hex_a3.hex_78.Thm_GlobalTheory_CompanionTheory_CentralDom_leviEmb_zLevi
import Theorems.hex_21.hex_65.Thm_GlobalTheory_CompanionTheory_CentralDom_unip_entries
import Theorems.hex_c8.hex_97.Thm_GlobalTheory_CompanionTheory_CentralDom_unipLower_entries
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer
import Theorems.hex_f2.hex_5a.Thm_GlobalTheory_SmGL_leviEmb_mem_normalizer_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CentralDom
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ}
variable {h : ℕ}
namespace GlobalTheory.CompanionTheory.CentralDom
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (J : Subgroup (GL (Fin N) k)), IsOpen (J : Set (GL (Fin N) k)) → IsCompact (J : Set (GL (Fin N) k)) → HasIwahoriFact k N J d hd → (∀ a, 0 < d a) → ∃ a : Levi k (Bl d), (∀ x : Levi k (Bl d), a * x = x * a) ∧ IsStrictlyDominant k N J d hd a ∧ ∀ U : Set (GL (Fin N) k), IsOpen U → (1 : GL (Fin N) k) ∈ U → ∃ j : ℕ, ∀ y ∈ KNl k N J d hd, (leviEmb k (stdBlocks d hd) a ^ j)⁻¹ * y * leviEmb k (stdBlocks d hd) a ^ j ∈ U := by
  intro k _ _ _ _ N h d hd J hJo hJc _ _
  have hc := fun (l : Fin N → ℤ) S hS U hU h1 => exists_contract (k := k) l J hJc S hS U hU h1
  obtain ⟨c₁, hc₁⟩ := hc (lam d hd) (unipRad k (stdBlocks d hd)) (unip_entries d hd) J hJo J.one_mem
  obtain ⟨c₂, hc₂⟩ := hc (-lam d hd) (unipRadLower k (stdBlocks d hd)) (unipLower_entries d hd) J hJo
    J.one_mem
  obtain ⟨c, hc1, hcc₁, hcc₂⟩ : ∃ c : ℕ, 1 ≤ c ∧ c₁ ≤ c ∧ c₂ ≤ c :=
    ⟨max c₁ c₂ + 1, by omega, by omega, by omega⟩
  let a : Levi k (Bl d) := zLevi d ((c : ℤ) • fun b : Fin h => -((b : ℕ) : ℤ))
  have hemb : leviEmb k (stdBlocks d hd) a = Zls.diagPow k N ((c : ℤ) • lam d hd) :=
    leviEmb_zLevi d hd _
  have hpow : ∀ j : ℕ, leviEmb k (stdBlocks d hd) a ^ j =
      Zls.diagPow k N (((j * c : ℕ) : ℤ) • lam d hd) := by
    intro j
    rw [hemb, diagPow_pow, smul_smul]
    push_cast
    rfl
  have hinv : ∀ j : ℕ, Zls.diagPow k N (((j * c : ℕ) : ℤ) • (-lam d hd)) =
      (leviEmb k (stdBlocks d hd) a ^ j)⁻¹ := by
    intro j
    rw [smul_neg, diagPow_neg, hpow]
  have hemb' : Zls.diagPow k N ((c : ℤ) • (-lam d hd)) = (leviEmb k (stdBlocks d hd) a)⁻¹ := by
    rw [smul_neg, diagPow_neg, hemb]
  have hcent : ∀ x : Levi k (Bl d), a * x = x * a := zLevi_comm d _
  refine ⟨a, hcent, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro n hn
    refine ⟨?_, ?_⟩
    · rw [hemb]
      exact hc₁ c hcc₁ n hn.1 hn.2
    · exact (Subgroup.mem_normalizer_iff.1 (leviEmb_mem_normalizer k _ a) n).1 hn.2
  · intro n hn
    refine ⟨?_, ?_⟩
    · have := hc₂ c hcc₂ n hn.1 hn.2
      rwa [hemb', inv_inv] at this
    · have := (Subgroup.mem_normalizer_iff.1
        (inv_mem (leviEmb_mem_normalizer_lower k (stdBlocks d hd) a)) n).1 hn.2
      rwa [inv_inv] at this
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [hcent x, mul_inv_cancel_right]
      exact hx
    · rw [mul_assoc, ← hcent x, inv_mul_cancel_left]
      exact hx
  · intro U hU h1
    obtain ⟨c₃, hc₃⟩ := hc (lam d hd) (unipRad k (stdBlocks d hd)) (unip_entries d hd) U hU h1
    refine ⟨c₃, fun n hn => ?_⟩
    rw [hpow]
    exact hc₃ _ (Nat.le_mul_of_pos_right _ hc1) n hn.1 hn.2
  · intro U hU h1
    obtain ⟨c₃, hc₃⟩ := hc (-lam d hd) (unipRadLower k (stdBlocks d hd)) (unipLower_entries d hd) U hU h1
    refine ⟨c₃, fun y hy => ?_⟩
    have := hc₃ _ (Nat.le_mul_of_pos_right _ hc1) y hy.1 hy.2
    rwa [hinv, inv_inv] at this
end GlobalTheory.CompanionTheory.CentralDom
