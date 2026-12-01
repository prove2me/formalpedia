-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.one_step_invariance_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:36:22.857545+00:00
-- url     : https://prove2.me/submissions/4ce8cadc-2956-4a94-b6ac-fc474368dd1a

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_4c.hex_5d.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_symMap_eq_one_level_down
import Theorems.hex_55.hex_04.Thm_Formalism_CohomologicalDescent_Symmetrization_apply_insertNth_eq_of_perm_invariant
import Theorems.hex_58.hex_a6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_perm_invariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
theorem insertNth_comp_perm_aux {α : Type*} {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ (g : Fin n → α) (x : α),
      (Fin.insertNth (α := fun _ => α) j x g) ∘ π = Fin.insertNth (α := fun _ => α) (π⁻¹ j) x (g ∘ ρ) := by
  have h : ∀ s, s ≠ π⁻¹ j ↔ π s ≠ j := by
    intro s; constructor
    · intro hs he; apply hs; rw [← he]; simp
    · intro hs he; apply hs; rw [he]; simp
  refine ⟨(finSuccAboveEquiv (π⁻¹ j)).trans ((π.subtypeEquiv h).trans (finSuccAboveEquiv j).symm), ?_⟩
  intro g x
  funext s
  by_cases hs : s = π⁻¹ j
  · subst hs; simp
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hs
    simp only [Function.comp_apply, Fin.insertNth_apply_succAbove]
    set m := (finSuccAboveEquiv j).symm ((π.subtypeEquiv h) ((finSuccAboveEquiv (π⁻¹ j)) i)) with hm
    have hjm : j.succAbove m = π ((π⁻¹ j).succAbove i) := by
      have e := (finSuccAboveEquiv j).apply_symm_apply ((π.subtypeEquiv h) ((finSuccAboveEquiv (π⁻¹ j)) i))
      rw [← hm] at e
      have e2 := congrArg Subtype.val e
      rw [finSuccAboveEquiv_apply] at e2
      exact e2.trans rfl
    rw [← hjm, Fin.insertNth_apply_succAbove]
    rfl

theorem contr_perm_aux {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) (v : R × P) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ Y : Tens R P M (n + 1),
      contr k j v (perm k π Y) = perm k ρ (contr k (π⁻¹ j) v Y) := by
  obtain ⟨ρ, hρ⟩ := insertNth_comp_perm_aux (α := R × P) π j
  refine ⟨ρ, fun Y => ?_⟩
  funext g
  show Y ((Fin.insertNth (α := fun _ => R × P) j v g) ∘ π) = Y (Fin.insertNth (α := fun _ => R × P) (π⁻¹ j) v (g ∘ ρ))
  rw [hρ]

theorem perm_permY_aux {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
    (π σ : Equiv.Perm (Fin n)) (Y : Tens R P M n) :
    perm k π (permY k σ Y) = permY k (π * σ * π⁻¹) (perm k π Y) := by
  funext g
  show Y _ = Y _
  congr 1
  funext s
  simp [Equiv.Perm.mul_apply]

theorem D_transport_aux {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R) {n : ℕ} (v : R × P) (z : Tens R P S.W (n + 1))
    (hz : ∀ σ, perm k σ z = z) (π : Equiv.Perm (Fin (n + 1))) (a b : Fin (n + 1)) :
    S.mu n (contr k (π b) v (permY k (Equiv.swap (π a) (π b)) z)) =
      S.mu n (contr k b v (permY k (Equiv.swap a b) z)) := by
  have e : permY k (Equiv.swap (π a) (π b)) z = perm k π (permY k (Equiv.swap a b) z) := by
    rw [perm_permY_aux, hz π, Equiv.swap_apply_apply]
  obtain ⟨ρ, hρ⟩ := contr_perm_aux (k := k) (M := S.W) π (π b) v
  rw [e, hρ, symMap_perm_invariant]
  simp

theorem D_const_aux {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R) {n : ℕ} (v : R × P) (z : Tens R P S.W (n + 1))
    (hz : ∀ σ, perm k σ z = z) (a b c d : Fin (n + 1)) (hab : a ≠ b) (hcd : c ≠ d) :
    S.mu n (contr k b v (permY k (Equiv.swap a b) z)) = S.mu n (contr k d v (permY k (Equiv.swap c d) z)) := by
  set D := fun a b : Fin (n + 1) => S.mu n (contr k b v (permY k (Equiv.swap a b) z)) with hD
  have hsym : ∀ a b, D a b = D b a := by
    intro a b
    have := D_transport_aux S v z hz (Equiv.swap a b) a b
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact this.symm
  have hleft : ∀ a a' b, a ≠ b → a' ≠ b → D a b = D a' b := by
    intro a a' b ha ha'
    have := D_transport_aux S v z hz (Equiv.swap a a') a b
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha')] at this
    exact this.symm
  have hright : ∀ a b b', a ≠ b → a ≠ b' → D a b = D a b' := by
    intro a b b' hb hb'
    rw [hsym a b, hsym a b']
    exact hleft b b' a (Ne.symm hb) (Ne.symm hb')
  show D a b = D c d
  by_cases had : a = d
  · subst had
    rw [hsym a b]
    exact hleft b c a (Ne.symm hab) hcd
  · rw [hright a b d hab had]
    exact hleft a c d had hcd

theorem omj_aux {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R) {n : ℕ} (z : Tens R P S.W (n + 1)) (j : Fin (n + 1))
    (b0 : R) (a0 : P) (g : Fin n → R × P) :
    Om k S.EW j z (Fin.insertNth (α := fun _ => R × P) j (b0, a0) g) =
      ∑ b, S.EW b b0 (z (Fin.insertNth (α := fun _ => R × P) j (b, a0) g)) := by
  simp only [Om, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, unitY, LinearMap.pi_apply, onM]
  simp [Fin.insertNth_apply_same, Fin.update_insertNth]
  rw [Finset.sum_eq_single b0 (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  simp only [if_pos rfl]
  rfl

theorem count_pairs_aux {X : Type*} [AddCommMonoid X] (n : ℕ) (C : X) :
    ∑ j : Fin (n + 1), ∑ l ∈ Finset.univ.filter (j < ·), (C + C) = (n + 1) • (n • C) := by
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ j : Fin (n + 1), ∑ l ∈ Finset.univ.filter (j < ·), C =
      ∑ l : Fin (n + 1), ∑ j ∈ Finset.univ.filter (· < l), C :=
    Finset.sum_comm' (fun j l => by simp)
  nth_rewrite 2 [h1]
  rw [← Finset.sum_add_distrib]
  have hc : ∀ j : Fin (n + 1),
      ∑ l ∈ Finset.univ.filter (j < ·), C + ∑ l ∈ Finset.univ.filter (· < j), C = n • C := by
    intro j
    rw [← Finset.sum_union]
    · have he : Finset.univ.filter (j < ·) ∪ Finset.univ.filter (· < j) = Finset.univ.erase j := by
        ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          ne_eq, and_true]
        constructor
        · rintro (h | h)
          · exact ne_of_gt h
          · exact ne_of_lt h
        · intro h; rcases lt_or_gt_of_ne h with h | h
          · exact Or.inr h
          · exact Or.inl h
      rw [he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]
      simp
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; exact lt_asymm h1 h2
  rw [Finset.sum_congr rfl (fun j _ => hc j), Finset.sum_const, Finset.card_univ, Fintype.card_fin]
theorem solution : OneStepInv := by
  intro k V P R _ _ _ _ _ _ _ S n v z hz
  obtain ⟨b0, a0⟩ := v
  rw [raising_symMap_eq_one_level_down]
  set A := S.mu n (contr k (Fin.last n) (b0, a0) (S.w • z - Om k S.EW (Fin.last n) z)) with hAdef
  set C := S.mu n (contr k (Fin.last n) (b0, a0) (permY k (Equiv.swap 0 (Fin.last n)) z)) with hCdef
  have hA : ∀ j, S.mu n (contr k j (b0, a0) (S.w • z - Om k S.EW j z)) = A := by
    intro j
    rw [hAdef]
    congr 1
    funext g
    show (S.w • z - Om k S.EW j z) (Fin.insertNth (α := fun _ => R × P) j (b0, a0) g) =
      (S.w • z - Om k S.EW (Fin.last n) z) (Fin.insertNth (α := fun _ => R × P) (Fin.last n) (b0, a0) g)
    simp only [Pi.sub_apply, Pi.smul_apply, omj_aux]
    rw [apply_insertNth_eq_of_perm_invariant k z hz j (Fin.last n)]
    congr 1
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [apply_insertNth_eq_of_perm_invariant k z hz j (Fin.last n)]
  have hC : ∀ a b : Fin (n + 1), a ≠ b →
      S.mu n (contr k b (b0, a0) (permY k (Equiv.swap a b) z)) = C := by
    intro a b hab
    have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro he
      have hn : n = 0 := by simpa using (congrArg Fin.val he).symm
      subst hn
      exact hab (Fin.ext (by have := a.isLt; have := b.isLt; omega))
    exact D_const_aux S (b0, a0) z hz a b 0 (Fin.last n) hab h0
  rw [raisingRemainder, map_sub]
  simp only [map_sum, map_add]
  rw [Finset.sum_congr rfl (fun j _ => hA j)]
  have hP : ∀ j : Fin (n + 1), ∀ l ∈ Finset.univ.filter (j < ·),
      S.mu n (contr k j (b0, a0) (permY k (Equiv.swap j l) z)) +
        S.mu n (contr k l (b0, a0) (permY k (Equiv.swap j l) z)) = C + C := by
    intro j l hl
    have hjl : j < l := (Finset.mem_filter.mp hl).2
    rw [Equiv.swap_comm j l, hC l j (ne_of_gt hjl), ← Equiv.swap_comm j l, hC j l (ne_of_lt hjl)]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (hP j)), count_pairs_aux]
  have hx : S.w • z - xJM k S.EW (Fin.last n) z = (S.w • z - Om k S.EW (Fin.last n) z) -
      ∑ j' ∈ Finset.univ.filter (· < Fin.last n), permY k (Equiv.swap j' (Fin.last n)) z := by
    simp [xJM, sub_sub, LinearMap.sum_apply]
  rw [hx, map_sub, map_sub, map_sum, map_sum, ← hAdef]
  rw [Finset.sum_congr rfl (fun j' hj' => hC j' (Fin.last n) (ne_of_lt (Finset.mem_filter.mp hj').2))]
  have hcard : (Finset.univ.filter (· < Fin.last n)).card = n := by
    have : Finset.univ.filter (· < Fin.last n) = Finset.univ.erase (Fin.last n) := by
      ext l; simp [Fin.lt_last_iff_ne_last]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
  simp only [Finset.sum_const, hcard, Finset.card_univ, Fintype.card_fin, smul_sub]

