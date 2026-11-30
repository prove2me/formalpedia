-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.raisingRemainder_of_perm_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:53:41.287795+00:00
-- url     : https://prove2.me/submissions/b1fa35f8-579b-44e0-94e5-ae3b71fda2fd

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c6.hex_e2.Thm_Formalism_CohomologicalDescent_Symmetrization_permSecond_apply_comp
import Theorems.hex_8a.hex_6e.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_apply_insertNth
import Theorems.hex_92.hex_c3.Thm_Formalism_CohomologicalDescent_Symmetrization_mixedCasimir_apply_sum
import Theorems.hex_46.hex_8a.Thm_Formalism_CohomologicalDescent_Symmetrization_swap_insertNth_eq_update
import Theorems.hex_55.hex_04.Thm_Formalism_CohomologicalDescent_Symmetrization_apply_insertNth_eq_of_perm_invariant
import Theorems.hex_01.hex_1f.Thm_Formalism_CohomologicalDescent_Symmetrization_sum_ordered_pairs_eq_sum_succAbove
import Theorems.hex_a2.hex_32.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_last_eq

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
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (v : R × P) (z : Tens R P S.W (n + 1)) (hz : ∀ σ, perm k σ z = z) :
    raisingRemainder S n v z = (n + 1) • contr k (Fin.last n) v (S.w • z - xJM k S.EW (Fin.last n) z) := by
  have hA : ∀ j, contr k j v (S.w • z - Om k S.EW j z) =
      contr k (Fin.last n) v (S.w • z - Om k S.EW (Fin.last n) z) := by
    intro j
    funext g
    simp only [contract_apply_insertNth, Pi.sub_apply, Pi.smul_apply, mixedCasimir_apply_sum,
      Fin.insertNth_apply_same, Fin.update_insertNth]
    rw [apply_insertNth_eq_of_perm_invariant k z hz j (Fin.last n)]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [apply_insertNth_eq_of_perm_invariant k z hz j (Fin.last n)]
  have hC : ∀ (s : Fin (n + 1)) (t : Fin n), contr k s v (permY k (Equiv.swap (s.succAbove t) s) z) =
      contr k (Fin.last n) v (permY k (Equiv.swap t.castSucc (Fin.last n)) z) := by
    intro s t
    funext g
    rw [contract_apply_insertNth, permSecond_apply_comp, swap_insertNth_eq_update, contract_apply_insertNth, permSecond_apply_comp]
    have h := swap_insertNth_eq_update (Fin.last n) t v g
    rw [Fin.succAbove_last] at h
    rw [h]
    exact apply_insertNth_eq_of_perm_invariant k z hz s (Fin.last n) _ _
  have hB : ∑ j, ∑ l ∈ Finset.univ.filter (j < ·),
      (contr k j v (permY k (Equiv.swap j l) z) + contr k l v (permY k (Equiv.swap j l) z)) =
      (n + 1) • ∑ t : Fin n, contr k (Fin.last n) v (permY k (Equiv.swap t.castSucc (Fin.last n)) z) := by
    have h1 := sum_ordered_pairs_eq_sum_succAbove n (fun s t => contr k s v (permY k (Equiv.swap t s) z))
    simp only [hC] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Equiv.swap_comm l j]
  unfold raisingRemainder
  rw [hB]
  simp only [hA]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, jucysMurphy_last_eq, ← smul_sub]
  congr 1
  simp only [map_sub, map_add, map_sum]
  abel
end Formalism.CohomologicalDescent.Symmetrization
