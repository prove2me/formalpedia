-- Prove2me | solution 1 for ThreeFlow.Inst.delete_cuts_of_roomy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:10:23.641033+00:00
-- url     : https://prove2.me/submissions/1ef83cb6-89fd-49e5-a048-63db7834887d

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_c4.hex_42.Thm_ThreeFlow_sum_kappa_of_not_crosses
public import Theorems.hex_53.hex_82.Thm_ThreeFlow_kappa_ne_zero_of_crosses
public import Theorems.hex_9f.hex_09.Thm_ThreeFlow_chi_eq_one
public import Theorems.hex_7b.hex_e1.Thm_ThreeFlow_chi_eq_zero
public import Theorems.hex_6c.hex_76.Thm_ThreeFlow_cutOK_of_roomy_sub_one


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} (hI : I.Good) (hR : I.NoTight) {e : E} {s : ZMod 3}
    (hs : s ≠ 0)
    (hsing : ∀ u ∈ I.W, Crosses I.M {u} e →
      CutOK (I.d {u} - 1) (I.β u - kappa I.M (fun _ => s) u e)) :
    ∀ A ⊆ I.W, A.Nonempty → A ≠ I.W →
      CutOK (I.d A - chi I.M A e) (I.bs A - ∑ v ∈ A, kappa I.M (fun _ => s) v e) := by
  intro A hA hne hW
  by_cases hcr : Crosses I.M A e
  · rw [chi_eq_one hcr]
    rcases Nat.lt_or_ge A.card 2 with h1 | h2
    · obtain ⟨u, rfl⟩ : ∃ u, A = {u} := card_eq_one.mp (by
        have := hne.card_pos
        omega)
      rw [sum_singleton, show I.bs {u} = I.β u from sum_singleton _ _]
      exact hsing u (hA (mem_singleton_self u)) hcr
    · have hk := kappa_ne_zero_of_crosses hcr (g := fun _ => s) hs
      have := cutOK_of_roomy_sub_one (hR A hA h2 hW) (neg_ne_zero.mpr hk)
      rwa [← sub_eq_add_neg] at this
  · rw [chi_eq_zero hcr, sum_kappa_of_not_crosses hcr, sub_zero, Nat.sub_zero]
    exact hI.cuts A hA hne hW
end ThreeFlow.Inst
