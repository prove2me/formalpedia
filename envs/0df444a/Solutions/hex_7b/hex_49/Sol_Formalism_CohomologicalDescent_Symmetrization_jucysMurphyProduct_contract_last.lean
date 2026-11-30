-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphyProduct_contract_last
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:48:35.638378+00:00
-- url     : https://prove2.me/submissions/59dbcfd9-05f7-4f52-b4ed-9cd20ffbe53e

import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Finset
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization

namespace Aux
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ} [DecidableEq R] [DecidableEq P] [Fintype R]
theorem casimir (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n) (g : Fin n → R × P) :
    Formalism.CohomologicalDescent.Symmetrization.Om k EM j z g = ∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2))) := by
  unfold Formalism.CohomologicalDescent.Symmetrization.Om
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single (g j).1]
  · rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    show (if (g j).1 = (g j).1 then LinearMap.proj (Function.update g j (b', (g j).2)) else 0 : _ →ₗ[k] M)
      (Formalism.CohomologicalDescent.Symmetrization.onM k (EM b' (g j).1) z) = _
    rw [if_pos rfl]
    rfl
  · intro b _ hb
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    show (if (g j).1 = b then LinearMap.proj (Function.update g j (b', (g j).2)) else 0 : _ →ₗ[k] M)
      (Formalism.CohomologicalDescent.Symmetrization.onM k (EM b' b) z) = _
    rw [if_neg (Ne.symm hb)]
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

theorem jmapp (EM : R → R → Module.End k M) (j : Fin n) (z : Tens R P M n) (g : Fin n → R × P) :
    xJM k EM j z g = (∑ b', EM b' (g j).1 (z (Function.update g j (b', (g j).2)))) +
      ∑ j' ∈ Finset.univ.filter (· < j), z (fun s => ((g (Equiv.swap j' j s)).1, (g s).2)) := by
  unfold Formalism.CohomologicalDescent.Symmetrization.xJM
  rw [LinearMap.add_apply, Pi.add_apply, casimir, LinearMap.sum_apply, Finset.sum_apply]
  rfl

theorem ins_c (v : R × P) (g : Fin n → R × P) (j : Fin n) :
    (Fin.last n).insertNth (α := fun _ => R × P) v g j.castSucc = g j := by
  rw [Fin.insertNth_last', Fin.snoc_castSucc]

theorem con (EM : R → R → Module.End k M) (j : Fin n) (v : R × P) (z : Tens R P M (n + 1)) :
    contr k (Fin.last n) v (xJM k EM j.castSucc z) = xJM k EM j (contr k (Fin.last n) v z) := by
  funext g
  show xJM k EM j.castSucc z ((Fin.last n).insertNth v g) = _
  rw [jmapp, jmapp]
  congr 1
  · refine Finset.sum_congr rfl (fun b' _ => ?_)
    rw [ins_c]
    show _ = EM b' (g j).1 (z ((Fin.last n).insertNth v (Function.update g j (b', (g j).2))))
    congr 2
    funext s
    refine Fin.lastCases ?_ (fun t => ?_) s
    · rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne', Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · rw [ins_c]
      by_cases h : t = j
      · subst h; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (fun e => h (Fin.castSucc_injective _ e)), Function.update_of_ne h, ins_c]
  · have e : Finset.univ.filter (· < j.castSucc) = (Finset.univ.filter (· < j)).map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castSuccEmb]
      constructor
      · intro h
        have hx : x.val < n := lt_of_lt_of_le h (le_of_lt j.isLt)
        exact ⟨⟨x.val, hx⟩, h, Fin.ext rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    rw [e, Finset.sum_map]
    refine Finset.sum_congr rfl (fun j' _ => ?_)
    show z _ = z ((Fin.last n).insertNth v (fun s => ((g (Equiv.swap j' j s)).1, (g s).2)))
    congr 1
    funext s
    refine Fin.lastCases ?_ (fun t => ?_) s
    · rw [Fin.coe_castSuccEmb, Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last j').ne' (Fin.castSucc_lt_last j).ne',
        Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · have sw : Equiv.swap j'.castSucc j.castSucc t.castSucc = (Equiv.swap j' j t).castSucc :=
        (Fin.castSucc_injective n).swap_apply j' j t
      show (((Fin.last n).insertNth (α := fun _ => R × P) v g (Equiv.swap j'.castSucc j.castSucc t.castSucc)).1,
          ((Fin.last n).insertNth (α := fun _ => R × P) v g t.castSucc).2)
        = (Fin.last n).insertNth (α := fun _ => R × P) v (fun s => ((g (Equiv.swap j' j s)).1, (g s).2)) t.castSucc
      rw [sw, ins_c, ins_c, ins_c]
end Aux
end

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
variable {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] {n : ℕ}
variable [DecidableEq R] [DecidableEq P]
variable [Fintype R]
theorem _root_.solution (EM : R → R → Module.End k M) (t : k) (v : R × P) (z : Tens R P M (n + 1)) :
    AA k EM n t (contr k (Fin.last n) v (t • z - xJM k EM (Fin.last n) z)) =
      contr k (Fin.last n) v (AA k EM (n + 1) t z)  := by
  have fac : ∀ (j : Fin n) (w : Tens R P M (n + 1)),
      (t • (1 : Module.End k (Tens R P M n)) - xJM k EM j : Module.End k (Tens R P M n)) (contr k (Fin.last n) v w)
        = contr k (Fin.last n) v ((t • (1 : Module.End k (Tens R P M (n+1))) - xJM k EM j.castSucc : Module.End k (Tens R P M (n+1))) w) := by
    intro j w
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, Aux.con, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    rfl
  have prodc : ∀ (l : List (Fin n)) (w : Tens R P M (n + 1)),
      ((l.map (fun j => (t • (1 : Module.End k (Tens R P M n)) - xJM k EM j : Module.End k (Tens R P M n)))).prod : Module.End k (Tens R P M n)) (contr k (Fin.last n) v w)
        = contr k (Fin.last n) v (((l.map (fun j => (t • (1 : Module.End k (Tens R P M (n+1))) - xJM k EM j.castSucc : Module.End k (Tens R P M (n+1))))).prod : Module.End k (Tens R P M (n+1))) w) := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons j l ih =>
      intro w
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply, ih, fac]
  have last : t • z - xJM k EM (Fin.last n) z = (t • (1 : Module.End k (Tens R P M (n+1))) - xJM k EM (Fin.last n) : Module.End k (Tens R P M (n+1))) z := rfl
  unfold Formalism.CohomologicalDescent.Symmetrization.AA
  rw [List.ofFn_succ' (n := n), List.concat_eq_append, List.prod_append, List.prod_singleton, Module.End.mul_apply, ← last,
    List.ofFn_eq_map, List.ofFn_eq_map, prodc]

