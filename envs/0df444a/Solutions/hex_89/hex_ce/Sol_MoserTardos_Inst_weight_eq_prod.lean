-- Prove2me | solution 1 for MoserTardos.Inst.weight_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:59:50.497677+00:00
-- url     : https://prove2.me/submissions/50b4c8e5-e5a7-4043-bade-69f3961e1636

module
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
public import Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
public import Definitions.hex_4d.hex_73.Def_MoserTardos_WitnessTree

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution (p : Fin n → ℝ) :
    ∀ (d : ℕ) (j : Fin n) (τ : I.Tr d j) (δ : ℕ),
      I.weight p d j τ = ((I.verts d j τ δ).map fun v => p v.1).prod
  | 0, _, τ, _ => PEmpty.elim τ
  | d + 1, j, τ, δ => by
    rw [weight, verts, Multiset.map_cons, Multiset.prod_cons, Multiset.map_bind,
      Multiset.prod_bind]
    congr 1
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun k _ => ?_
    rcases h : τ k with _ | σ
    · simp
    · exact solution p d k σ (δ + 1)
end MoserTardos.Inst
