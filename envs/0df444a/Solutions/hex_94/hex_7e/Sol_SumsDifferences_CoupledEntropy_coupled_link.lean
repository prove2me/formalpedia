-- Prove2me | solution 1 for SumsDifferences.CoupledEntropy.coupled_link
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:50.420831+00:00
-- url     : https://prove2.me/submissions/db5699a9-d319-45f8-8ea4-2eede554066f

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_0b.hex_11.Def_SumDifference_ProductLaw
public import Definitions.hex_ae.hex_8c.Def_SumDifference_EntropySumsetCalculus
public import Theorems.hex_84.hex_04.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_entropy_of_injOn
public import Theorems.hex_f0.hex_d3.Thm_SumsDifferences_CoupledEntropy_pushEntropy_eq_ent
public import Theorems.hex_13.hex_c0.Thm_SumsDifferences_CoupledEntropy_pushWeight_support_id
public import Theorems.hex_cf.hex_33.Thm_SumsDifferences_CoupledEntropy_IsLaw_nonneg_on
public import Theorems.hex_60.hex_c8.Thm_SumsDifferences_CoupledEntropy_pushWeight_add_eq_mul
public import Theorems.hex_09.hex_54.Thm_SumsDifferences_CoupledEntropy_pushWeight_fst_eq_margFst
public import Theorems.hex_6e.hex_ad.Thm_SumsDifferences_CoupledEntropy_pushWeight_snd_eq_margSnd
public import Theorems.hex_60.hex_5d.Thm_SumsDifferences_CoupledEntropy_uniform_sum
public import Theorems.hex_c9.hex_a1.Thm_SumsDifferences_entropy_product
public import Theorems.hex_fe.hex_cf.Thm_SumsDifferences_entropy_uniform
public import Theorems.hex_0e.hex_cf.Thm_SumsDifferences_productLaw_nonneg
public import Theorems.hex_52.hex_6f.Thm_SumsDifferences_productLaw_sum
public import Theorems.hex_52.hex_a1.Thm_SumsDifferences_pushEntropy_pair_le


set_option autoImplicit true
@[expose] public section
public section
open Finset Real Pointwise
open SumsDifferences
open SumsDifferences.CoupledEntropy
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
namespace SumsDifferences.CoupledEntropy
theorem _root_.solution {Γ : Finset (G × G)} (hΓ : Γ.Nonempty)
    (hinj : ∀ q ∈ Γ, ∀ q' ∈ Γ, q.1 - q.2 = q'.1 - q'.2 → q = q')
    {w : AddMonoidAlgebra ℝ G} (hw : IsLaw w) :
    Real.log #Γ + ent w ≤ ent (margFst Γ * w) + ent (margSnd Γ * w) := by
  classical
  have hu0 : ∀ q ∈ Γ, 0 ≤ (fun _ => (#Γ : ℝ)⁻¹) q := fun _ _ => by positivity
  have hp := productLaw_nonneg hu0 hw.nonneg_on
  have hs := productLaw_sum (uniform_sum hΓ) hw.2
  have h := pushEntropy_pair_le hp hs (fun ω : (G × G) × G => ω.1.1 + ω.2)
    (fun ω : (G × G) × G => ω.1.2 + ω.2)
  have hΦ : Set.InjOn (fun ω : (G × G) × G => (ω.1.1 + ω.2, ω.1.2 + ω.2))
      ↑(Γ ×ˢ w.coeff.support) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    have ha' := Finset.mem_product.mp ha
    have hb' := Finset.mem_product.mp hb
    have hq : a.1 = b.1 := hinj _ ha'.1 _ hb'.1 (by
      have e1 : a.1.1 - a.1.2 = (a.1.1 + a.2) - (a.1.2 + a.2) := by abel
      have e2 : b.1.1 - b.1.2 = (b.1.1 + b.2) - (b.1.2 + b.2) := by abel
      rw [e1, e2, hab.1, hab.2])
    have ht : a.2 = b.2 := by
      have := hab.1
      rw [hq] at this
      exact add_left_cancel this
    exact Prod.ext hq ht
  rw [pushEntropy_eq_entropy_of_injOn hΦ] at h
  have hent : entropy (Γ ×ˢ w.coeff.support) (productLaw (fun _ => (#Γ : ℝ)⁻¹) (⇑w.coeff))
      = Real.log #Γ + ent w := by
    rw [show productLaw (fun _ => (#Γ : ℝ)⁻¹) (⇑w.coeff)
        = fun z : (G × G) × G => (fun _ => (#Γ : ℝ)⁻¹) z.1 * (⇑w.coeff) z.2 from rfl,
      entropy_product hu0 hw.nonneg_on (uniform_sum hΓ) hw.2, entropy_uniform]
    rfl
  have e1 : pushEntropy (Γ ×ˢ w.coeff.support) (productLaw (fun _ => (#Γ : ℝ)⁻¹) (⇑w.coeff))
      (fun ω : (G × G) × G => ω.1.1 + ω.2) = ent (margFst Γ * w) :=
    pushEntropy_eq_ent (pushWeight_add_eq_mul (F₂ := id) (pushWeight_fst_eq_margFst Γ)
      (pushWeight_support_id w))
  have e2 : pushEntropy (Γ ×ˢ w.coeff.support) (productLaw (fun _ => (#Γ : ℝ)⁻¹) (⇑w.coeff))
      (fun ω : (G × G) × G => ω.1.2 + ω.2) = ent (margSnd Γ * w) :=
    pushEntropy_eq_ent (pushWeight_add_eq_mul (F₂ := id) (pushWeight_snd_eq_margSnd Γ)
      (pushWeight_support_id w))
  rw [hent, e1, e2] at h
  exact h
end SumsDifferences.CoupledEntropy
