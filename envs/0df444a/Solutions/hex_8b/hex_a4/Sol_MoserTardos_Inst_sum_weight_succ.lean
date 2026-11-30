-- Prove2me | solution 1 for MoserTardos.Inst.sum_weight_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:37:02.157583+00:00
-- url     : https://prove2.me/submissions/9a2a074b-f52b-4672-a3eb-d4c86c8a836b

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson

set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
namespace MoserTardos.Inst
theorem _root_.solution (p : Fin n → ℝ) (d : ℕ) (j : Fin n) :
    ∑ τ : I.Tr (d + 1) j, I.weight p (d + 1) j τ =
      p j * ∏ k : I.nbrIncl j, (1 + ∑ σ : I.Tr d k, I.weight p d k σ) := by
  show ∑ τ : ((k : I.nbrIncl j) → Option (I.Tr d k)), p j * ∏ k : I.nbrIncl j,
      (match τ k with
        | none => 1
        | some σ => I.weight p d k σ) = _
  rw [← Finset.mul_sum]
  congr 1
  have h : ∀ k : I.nbrIncl j, (1 + ∑ σ : I.Tr d k, I.weight p d k σ) =
      ∑ o : Option (I.Tr d k), (match o with
        | none => (1 : ℝ)
        | some σ => I.weight p d k σ) := fun k => by
    rw [Fintype.sum_option]
  rw [Finset.prod_congr rfl fun k _ => h k, Fintype.prod_sum]
end MoserTardos.Inst
