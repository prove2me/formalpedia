-- Prove2me | solution 1 for SixFlow.MG.walk_flow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:59:36.095197+00:00
-- url     : https://prove2.me/submissions/3d4e9275-38ae-4173-9596-7d1066638c64

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_5e.hex_f4.Thm_SixFlow_MG_shadow_adj
public import Theorems.hex_89.hex_ef.Thm_SixFlow_MG_bd_add
public import Theorems.hex_1a.hex_4e.Thm_SixFlow_MG_bd_sub
public import Theorems.hex_31.hex_5b.Thm_SixFlow_MG_bd_ind_single

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution {Q : Finset E} (hQ : Q ⊆ M.act) {a b : V} (p : (M.shadow Q).Walk a b) :
    ∃ h : E → ℤ, (∀ e, e ∉ Q → h e = 0) ∧
      ∀ v, M.bd h v = (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
  induction p with
  | nil => exact ⟨0, fun _ _ => rfl, fun v => by simp [bd]⟩
  | @cons a c b hadj p ih =>
    obtain ⟨h, hs, hb⟩ := ih
    rw [shadow_adj] at hadj
    obtain ⟨⟨e, he, he'⟩, hne⟩ := hadj
    have heA := hQ he
    rcases Sym2.eq_iff.mp he' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨h + ind {e} 1, fun e' he'' => ?_, fun v => ?_⟩
      · have : e' ≠ e := fun h => he'' (h ▸ he)
        simp [hs e' he'', ind, this]
      · rw [bd_add, Pi.add_apply, hb, bd_ind_single heA, h1, h2]
        by_cases hva : v = a <;> by_cases hvc : v = c <;> by_cases hvb : v = b <;>
          simp_all [eq_comm]
    · refine ⟨h - ind {e} 1, fun e' he'' => ?_, fun v => ?_⟩
      · have : e' ≠ e := fun h => he'' (h ▸ he)
        simp [hs e' he'', ind, this]
      · rw [bd_sub, Pi.sub_apply, hb, bd_ind_single heA, h1, h2]
        by_cases hva : v = a <;> by_cases hvc : v = c <;> by_cases hvb : v = b <;>
          simp_all [eq_comm]
end SixFlow.MG
