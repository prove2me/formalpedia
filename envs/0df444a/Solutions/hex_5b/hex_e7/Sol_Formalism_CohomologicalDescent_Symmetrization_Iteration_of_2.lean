-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.Iteration_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:08.231163+00:00
-- url     : https://prove2.me/submissions/b544da87-795f-4b49-ba78-53e08c660ad5

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_3c.hex_be.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_apply_snoc
import Theorems.hex_7b.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphyProduct_contract_last
import Theorems.hex_e5.hex_76.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_last_perm_invariant
import Theorems.hex_39.hex_d0.Thm_Formalism_CohomologicalDescent_Symmetrization_generators_satisfy_gl_relations
import Theorems.hex_9a.hex_07.Thm_Formalism_CohomologicalDescent_Symmetrization_perm_sum_over_perms_eq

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (h1 : OneStepInv) (h2 : AAComm) (h3 : MuEquivariant) : Iteration := by
  intro k V P R _ _ _ _ _ _ _ _ S n
  induction n with
  | zero =>
    intro h z _
    simp only [HidaSetting.Ew, HidaSetting.mu, AA, List.ofFn_zero, List.prod_nil, Nat.factorial_zero, one_smul,
      Module.End.one_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, HidaSetting.Fw,
      Submodule.subtype_apply]
    rw [Fintype.sum_unique]
    congr 2
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro h z hz
    set v := h (Fin.last n) with hv
    set h' : Fin n → R × P := fun s => h s.castSucc with hh'
    have hEw : S.Ew h = S.Ew h' * S.e v := by
      unfold HidaSetting.Ew
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    set Rr := contr k (Fin.last n) v (S.w • z - xJM k S.EW (Fin.last n) z) with hRr
    set X := AA k S.EW (n + 1) S.w z with hX
    have hXinv : ∀ σ, perm k σ X = X := by
      intro σ
      have := ((h2 k R P S.W S.EW (generators_satisfy_gl_relations S) (n + 1) σ).2.2 S.w).2
      have h4 := congrArg (fun T : Module.End k (Tens R P S.W (n + 1)) => T z) this.eq
      simp only [Module.End.mul_apply] at h4
      rw [hX, h4, hz]
    have hAR : AA k S.EW n S.w Rr = contr k (Fin.last n) v X := jucysMurphyProduct_contract_last S.EW S.w v z
    set Y := ∑ σ : Equiv.Perm (Fin n), perm k σ Rr with hY
    have hmuY : S.mu n Y = n.factorial • S.mu n Rr := by
      rw [hY, map_sum, Finset.sum_congr rfl (fun σ _ => (h3 k V P R S n Rr).2.2 σ)]
      simp [Fintype.card_perm]
    have hAY : AA k S.EW n S.w Y = n.factorial • contr k (Fin.last n) v X := by
      rw [hY, map_sum]
      have : ∀ σ : Equiv.Perm (Fin n), AA k S.EW n S.w (perm k σ Rr) = contr k (Fin.last n) v X := by
        intro σ
        have := ((h2 k R P S.W S.EW (generators_satisfy_gl_relations S) n σ).2.2 S.w).2
        have h4 := congrArg (fun T : Module.End k (Tens R P S.W n) => T Rr) this.eq
        simp only [Module.End.mul_apply] at h4
        rw [← h4, hAR, contract_last_perm_invariant v X hXinv]
      rw [Finset.sum_congr rfl (fun σ _ => this σ)]
      simp [Fintype.card_perm]
    have hIH := ih h' Y (perm_sum_over_perms_eq Rr)
    have hval : (contr k (Fin.last n) v X) h' = X h := by
      rw [contract_last_apply_snoc]
      congr 1
      exact Fin.snoc_init_self h
    rw [hmuY, hAY, map_nsmul] at hIH
    have hc : S.Ew h' (S.mu n Rr) = n.factorial • ((X h : S.W) : V) := by
      apply nsmul_right_injective (Nat.factorial_ne_zero n)
      simp only
      rw [hIH, Pi.smul_apply, hval]
      simp
    rw [hEw, Module.End.mul_apply, h1 k V P R S n v z hz, map_nsmul, hc, Nat.factorial_succ, mul_smul]
end Formalism.CohomologicalDescent.Symmetrization
