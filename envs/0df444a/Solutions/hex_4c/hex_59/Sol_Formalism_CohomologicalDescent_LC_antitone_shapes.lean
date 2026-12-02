-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.antitone_shapes
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T08:08:14.518102+00:00
-- url     : https://prove2.me/submissions/b0eff37b-66b7-4565-b031-708417269976

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_54.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_AntitoneShapes
import Theorems.hex_ac.hex_e5.Thm_Formalism_CohomologicalDescent_LC_lcb_transp
import Theorems.hex_da.hex_82.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_apply_sum_fiber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem cont_comp_perm_aux {ι : Type} {n : ℕ} (g : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    cont (g ∘ σ) = cont g := by
  apply Subtype.ext
  simp only [cont]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem pair_exists_aux {P : Type*} [Fintype P] {n i : ℕ} (hn : i + Fintype.card P < n) (h : Fin n → P) :
    ∃ ab : Fin n × Fin n, ab.1 < ab.2 ∧ i ≤ ab.1.val ∧ ab.2.val ≤ i + Fintype.card P ∧ h ab.1 = h ab.2 := by
  let e : Fin (Fintype.card P + 1) → P := fun t => h ⟨i + t.val, by have := t.isLt; omega⟩
  obtain ⟨t1, t2, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt e (by simp)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨(⟨i + t1.val, by have := t1.isLt; omega⟩, ⟨i + t2.val, by have := t2.isLt; omega⟩), ?_, ?_, ?_, heq⟩
    · show i + t1.val < i + t2.val; have : t1.val < t2.val := hlt; omega
    · show i ≤ i + t1.val; omega
    · show i + t2.val ≤ i + Fintype.card P; have := t2.isLt; omega
  · refine ⟨(⟨i + t2.val, by have := t2.isLt; omega⟩, ⟨i + t1.val, by have := t1.isLt; omega⟩), ?_, ?_, ?_, heq.symm⟩
    · show i + t2.val < i + t1.val; have : t2.val < t1.val := hlt; omega
    · show i ≤ i + t2.val; omega
    · show i + t1.val ≤ i + Fintype.card P; have := t1.isLt; omega
theorem solution : Anti := by
  intro K R P M _ _ _ _ _ _ _ _ n i hn u hu
  have htr := lcb_transp (K := K) i (Fintype.card P) u hu
  have hsw : ∀ a b : Fin n, a < b → i ≤ a.val → b.val ≤ i + Fintype.card P →
      permY K (Equiv.swap a b) u = - u := fun a b hab ha hb =>
    htr (b.val - a.val - 1) a b ha (by have : a.val < b.val := hab; omega) hb
  let pr : (Fin n → P) → Fin n × Fin n := fun h => Classical.choose (pair_exists_aux hn h)
  have hpr : ∀ h, (pr h).1 < (pr h).2 ∧ i ≤ (pr h).1.val ∧ (pr h).2.val ≤ i + Fintype.card P ∧
      h (pr h).1 = h (pr h).2 := fun h => Classical.choose_spec (pair_exists_aux hn h)
  let τ : (Fin n → R × P) → (Fin n → R × P) := fun g =>
    fun s => ((g (Equiv.swap (pr (fun s => (g s).2)).1 (pr (fun s => (g s).2)).2 s)).1, (g s).2)
  have hτu : ∀ g, u (τ g) = - u g := by
    intro g
    have h := hpr (fun s => (g s).2)
    exact congrFun (hsw _ _ h.1 h.2.1 h.2.2.1) g
  have hττ : ∀ g, τ (τ g) = g := by
    intro g; funext s
    simp only [τ, Equiv.swap_apply_self]
  have hτcomp : ∀ g, τ g = g ∘ Equiv.swap (pr (fun s => (g s).2)).1 (pr (fun s => (g s).2)).2 := by
    intro g; funext s
    have hab := (hpr (fun s => (g s).2)).2.2.2
    simp only [τ, Function.comp_apply]
    refine Prod.ext rfl ?_
    show (g s).2 = (g (Equiv.swap _ _ s)).2
    by_cases h1 : s = (pr (fun s => (g s).2)).1
    · rw [h1, Equiv.swap_apply_left]; exact hab
    · by_cases h2 : s = (pr (fun s => (g s).2)).2
      · rw [h2, Equiv.swap_apply_right]; exact hab.symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hcont : ∀ g, cont (τ g) = cont g := fun g => by rw [hτcomp]; exact cont_comp_perm_aux g _
  funext m
  rw [toSym_apply_sum_fiber]
  refine Finset.sum_involution (fun g _ => τ g) (fun g _ => by rw [hτu]; exact add_neg_cancel _)
    (fun g _ hne heq => hne ?_) (fun g hg => ?_) (fun g _ => hττ g)
  · have h2 := hτu g
    rw [heq] at h2
    have h3 : (2 : K) • u g = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [hcont]; exact hg

