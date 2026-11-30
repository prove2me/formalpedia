-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.ent_le_ent_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:40.693175+00:00
-- url     : https://prove2.me/submissions/31350462-40c2-41e4-b778-e563fa4fa386

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_0c.hex_48.Thm_SumsDifferences_CoupledEntropy_ent_eq_pushEntropy_id
public import Theorems.hex_cf.hex_33.Thm_SumsDifferences_CoupledEntropy_IsLaw_nonneg_on
public import Theorems.hex_0a.hex_7b.Thm_SumsDifferences_CoupledEntropy_ent_mul_eq_pushEntropy
public import Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg
public import Theorems.hex_52.hex_6f.Thm_SumsDifferences_productLaw_sum
public import Theorems.hex_1c.hex_07.Thm_SumsDifferences_pushEntropy_eq_of_comp
public import Theorems.hex_52.hex_a1.Thm_SumsDifferences_pushEntropy_pair_le
public import Theorems.hex_3f.hex_2f.Thm_SumsDifferences_pushEntropy_productLaw_pair
public import Theorems.hex_d5.hex_a7.Thm_SumsDifferences_pushEntropy_productLaw_snd


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {f g : AddMonoidAlgebra ℝ G} (hf : IsLaw f) (hg : IsLaw g) :
    ent f ≤ ent (f * g) := by
  classical
  have hp := productLaw_nonneg hf.nonneg_on hg.nonneg_on
  have hs := productLaw_sum hf.2 hg.2
  -- `H(X + Y, Y) = H(X, Y) = H(X) + H(Y)`
  have h1 : pushEntropy (f.coeff.support ×ˢ g.coeff.support) (productLaw (⇑f.coeff) (⇑g.coeff))
      (fun ω => (ω.1 + ω.2, ω.2))
      = pushEntropy (f.coeff.support ×ˢ g.coeff.support) (productLaw (⇑f.coeff) (⇑g.coeff))
      (fun ω => (id ω.1, id ω.2)) :=
    pushEntropy_eq_of_comp hp (fun c : G × G => (c.1 - c.2, c.2))
      (fun c : G × G => (c.1 + c.2, c.2)) (fun ω _ => by simp) (fun ω _ => rfl)
  rw [pushEntropy_productLaw_pair hf.nonneg_on hg.nonneg_on hf.2 hg.2, ← ent_eq_pushEntropy_id,
    ← ent_eq_pushEntropy_id] at h1
  have h2 := pushEntropy_pair_le hp hs (fun ω : G × G => ω.1 + ω.2) (fun ω : G × G => ω.2)
  have h3 : pushEntropy (f.coeff.support ×ˢ g.coeff.support) (productLaw (⇑f.coeff) (⇑g.coeff))
      (fun ω => ω.2) = ent g := by
    exact (pushEntropy_productLaw_snd hf.nonneg_on hg.nonneg_on hf.2 hg.2 (id : G → G)).trans
      (ent_eq_pushEntropy_id g).symm
  rw [h1, h3, ← ent_mul_eq_pushEntropy] at h2
  linarith
end SumsDifferences.CoupledEntropy
