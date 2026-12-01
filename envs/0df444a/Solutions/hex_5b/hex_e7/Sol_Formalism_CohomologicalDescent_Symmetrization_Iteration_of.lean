-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.Iteration_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T04:53:42.622113+00:00
-- url     : https://prove2.me/submissions/19e3d439-5e9f-428e-b32f-4c383c34c1f2

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_58.hex_a6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_perm_invariant
import Theorems.hex_7b.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_contract_last
import Theorems.hex_3c.hex_be.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_apply_snoc
import Theorems.hex_1a.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_zero_eq_default
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
theorem snoc_perm_aux {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∃ τ : Equiv.Perm (Fin (n + 1)),
    ∀ {α : Type} (g : Fin n → α) (v : α),
      (Fin.snoc (α := fun _ => α) (g ∘ σ) v : Fin (n + 1) → α) = (Fin.snoc (α := fun _ => α) g v) ∘ τ := by
  refine ⟨finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm), ?_⟩
  intro α g v
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp
theorem solution (h1 : OneStepInv) (h2 : AAComm) (h3 : MuEquivariant) : Iteration := by
  intro k V P R _ _ _ _ _ _ _ _ S n
  induction n with
  | zero =>
    intro h z _
    have hh : h = default := Subsingleton.elim _ _
    subst hh
    simp [HidaSetting.Ew, AA, symMap_zero_eq_default]
  | succ n ih =>
    intro h z hz
    set v := h (Fin.last n) with hv
    set h' : Fin n → R × P := fun i => h i.castSucc with hh'
    set z' := contr k (Fin.last n) v (S.w • z - xJM k S.EW (Fin.last n) z) with hz'
    have hEw : S.Ew h = S.Ew h' * S.e v := by
      rw [HidaSetting.Ew, HidaSetting.Ew, List.ofFn_succ', List.prod_concat]
    have hstep := h1 k V P R S n v z hz
    have hAA : AA k S.EW n S.w z' = contr k (Fin.last n) v (AA k S.EW (n + 1) S.w z) :=
      jucysMurphyProduct_contract_last _ _ _ _
    have hY : ∀ τ : Equiv.Perm (Fin (n + 1)),
        perm k τ (AA k S.EW (n + 1) S.w z) = AA k S.EW (n + 1) S.w z := by
      intro τ
      have hc := ((h2 k R P S.W S.EW (generators_satisfy_gl_relations S) (n + 1) τ).2.2 S.w).2
      calc perm k τ (AA k S.EW (n + 1) S.w z) = (perm k τ * AA k S.EW (n + 1) S.w : Module.End k (Tens R P S.W (n + 1))) z := rfl
        _ = (AA k S.EW (n + 1) S.w * perm k τ : Module.End k (Tens R P S.W (n + 1))) z := by rw [hc.eq]
        _ = AA k S.EW (n + 1) S.w z := by rw [Module.End.mul_apply, hz]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        AA k S.EW n S.w (perm k σ z') h' = AA k S.EW n S.w z' h' := by
      intro σ
      have hc := ((h2 k R P S.W S.EW (generators_satisfy_gl_relations S) n σ).2.2 S.w).2
      have e1 : AA k S.EW n S.w (perm k σ z') = perm k σ (AA k S.EW n S.w z') := by
        rw [← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply]
      rw [e1, hAA]
      obtain ⟨τ, hτ⟩ := snoc_perm_aux σ
      show contr k (Fin.last n) v (AA k S.EW (n + 1) S.w z) (h' ∘ σ) = _
      rw [contract_last_apply_snoc, contract_last_apply_snoc, hτ]
      conv_rhs => rw [← hY τ]
      rfl
    have hkey : S.Ew h' (S.mu n z') = n.factorial • ((AA k S.EW n S.w z' h' : S.W) : V) := by
      set Z := ∑ σ : Equiv.Perm (Fin n), perm k σ z' with hZdef
      have hZ : ∀ τ : Equiv.Perm (Fin n), perm k τ Z = Z := by
        intro τ
        simp only [Z, map_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => ?_)
        rw [← Module.End.mul_apply]
        congr 1
      have hI := ih h' Z hZ
      have hmu : S.mu n Z = n.factorial • S.mu n z' := by
        simp [Z, map_sum, symMap_perm_invariant, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      have hAAZ : AA k S.EW n S.w Z h' = n.factorial • AA k S.EW n S.w z' h' := by
        simp only [Z, map_sum, Finset.sum_apply, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [hmu, map_nsmul, hAAZ] at hI
      apply nsmul_right_injective (Nat.factorial_ne_zero n)
      simpa using hI
    calc S.Ew h (S.mu (n + 1) z) = S.Ew h' (S.e v (S.mu (n + 1) z)) := by rw [hEw]; rfl
      _ = (n + 1) • S.Ew h' (S.mu n z') := by rw [hstep, map_nsmul]
      _ = (n + 1) • n.factorial • ((AA k S.EW n S.w z' h' : S.W) : V) := by rw [hkey]
      _ = (n + 1).factorial • ((AA k S.EW (n + 1) S.w z h : S.W) : V) := by
        rw [hAA, contract_last_apply_snoc]
        have hs : (Fin.snoc (α := fun _ => R × P) h' v : Fin (n + 1) → R × P) = h := Fin.snoc_init_self h
        rw [hs, Nat.factorial_succ, mul_nsmul, smul_comm]

