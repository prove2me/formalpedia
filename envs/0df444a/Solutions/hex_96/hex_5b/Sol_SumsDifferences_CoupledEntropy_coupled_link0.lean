-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.coupled_link0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:17:25.799813+00:00
-- url     : https://prove2.me/submissions/da0c64d5-4555-424c-b3d5-a84756eac1e8

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_84.hex_04.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_entropy_of_injOn
public import Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
public import Theorems.hex_09.hex_54.Thm_SumsDifferences_CoupledEntropy_pushWeight_fst_eq_margFst
public import Theorems.hex_6e.hex_ad.Thm_SumsDifferences_CoupledEntropy_pushWeight_snd_eq_margSnd
public import Theorems.hex_60.hex_5d.Thm_SumsDifferences_CoupledEntropy_uniform_sum
public import Theorems.hex_fe.hex_cf.Thm_SumsDifferences_entropy_uniform
public import Theorems.hex_52.hex_a1.Thm_SumsDifferences_pushEntropy_pair_le


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
omit [AddCommGroup G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty) :
    Real.log #Γ ≤ ent (margFst Γ) + ent (margSnd Γ) := by
  classical
  have h := pushEntropy_pair_le (fun _ _ => by positivity) (uniform_sum hΓ)
    (Prod.fst : G × G → G) (Prod.snd : G × G → G)
  rw [pushEntropy_eq_ent (pushWeight_fst_eq_margFst Γ),
    pushEntropy_eq_ent (pushWeight_snd_eq_margSnd Γ),
    pushEntropy_eq_entropy_of_injOn (fun a _ b _ hab => by
      simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.1 hab.2), entropy_uniform] at h
  exact h
end SumsDifferences.CoupledEntropy
